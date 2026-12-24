import Nunatak.Engine.Keygen.Proof.Bind.Twins
import Nunatak.Engine.Keygen.Proof.Bind.Rare
/-! # The draws of the pair, made before the run

The reduction over the byte game is one host over the oracles. On both sides the draws of the pair's two instances may be made
before the adversary runs. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Bind
open Classical Function Common Nunatak.Protocol Nunatak.Whole Sound
variable {G : FieldQ} {κ : Kem} {Yb Y α : Type} {L : ℕ}
variable {c : Party} (C : Wire.Code G L) (nm : Str64 → Bytes → Str64) (Mac : Str32 → Bytes → Wire.Tag)
  (F : Str32 → Name → (Yb × Wire.Link L) × KRec G) (expandA : Rho → Mat) (dg : Digest G κ) {K : Party → ℕ} {w : Draws κ}

/-! ## Swapping one party's draws -/

/-- The draws `v` with the entries of party `i` taken from `w`. -/
def put (i : Party) (w v : Draws κ) : Draws κ := (update v.1 i (w.1 i), update v.2.1 i (w.2.1 i), v.2.2)
theorem put_put (i : Party) (w v : Draws κ) : put i (put i v w) (put i w v) = v := by
  simp [put]
theorem put_comm {i j : Party} (h : i ≠ j) (w w' v : Draws κ) : put i w (put j w' v) = put j w' (put i w v) := by
  simp only [put, update_comm h]
section
variable {Q β : Type} {R : Q → Type}
theorem sample_prod {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] (g : A → B → Prog Q R β) :
    (sample (unif A) >>= fun a => sample (unif B) >>= g a).Same (sample (unif (A × B)) >>= fun x => g x.1 x.2) := by
  rw [unif_prod]
  exact Prog.Same.sample_pair _ _ g
theorem draws_same (g : Draws κ → Prog Q R β) : (draws >>= g).Same (sample (unif (Draws κ)) >>= g) := by
  simp only [draws, bind_assoc, pure_bind]
  exact (Prog.Same.right _ fun a => sample_prod fun b k => g (a, b, k)).trans (sample_prod fun a x => g (a, x))
theorem put_same (i : Party) (g : Draws κ → Prog Q R β) :
    (sample (unif (Draws κ)) >>= fun v => sample (unif (Draws κ)) >>= fun w => g (put i w v)).Same
      (sample (unif (Draws κ)) >>= g) :=
  (sample_prod fun v w => g (put i w v)).trans ((Prog.Same.sample_unif_equiv
    (⟨fun x => (put i x.2 x.1, put i x.1 x.2), fun x => (put i x.2 x.1, put i x.1 x.2),
      fun x => Prod.ext (put_put i x.2 x.1) (put_put i x.1 x.2), fun x => Prod.ext (put_put i x.2 x.1) (put_put i x.1 x.2)⟩ :
      Draws κ × Draws κ ≃ Draws κ × Draws κ) fun x => g x.1).trans
    ((sample_prod fun v _ => g v).symm.trans (Prog.Same.right _ fun v => Prog.Same.sample_const _ (g v))))
end
variable [Fintype Yb] [Nonempty Yb] (c K)

/-! ## The game -/

theorem host_congr {new new' : Runs G κ Yb L → OProg G κ (Draws κ)} (x) {s : Runs G κ Yb L} (e : isStart x → new s = new' s) :
    hostOn c C nm Mac F expandA dg new x s = hostOn c C nm Mac F expandA dg new' x s := by
  rcases x with x | ρ | ⟨k, i, bad, peer, d, src, xs⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩ | ⟨k, i⟩
  case inr.start => simp only [hostOn, e rfl]
  all_goals rfl
/-- The draws of party `i` in run `k` may be made first. -/
theorem plant_one (f : ℕ → Draws κ → Draws κ) (i : Party) (k : ℕ) (hf : ∀ w v, f k (put i w v) = put i w (f k v))
    (B : Adversary G κ Yb α) : (B.serve (hostOn c C nm Mac F expandA dg fun s => f s.length <$> draws) []).Same
      (sample (unif (Draws κ)) >>= fun w => B.serve (hostOn c C nm Mac F expandA dg fun s =>
        (fun v => if s.length = k then put i w (f s.length v) else f s.length v) <$> draws) []) := by
  refine early_run _ (fun s => s.length ≤ k) (fun x s h => ⟨fun w => ?_, ?_⟩) (fun x s _ => ?_) B []
  · exact host_congr c C nm Mac F expandA dg x fun _ => by simp only [if_neg (show s.length ≠ k by omega)]
  · exact leaves_mono (host_length c C nm Mac F expandA dg _ x s) fun y e => by omega
  by_cases a : isStart x ∧ s.length = k
  swap
  · exact .inl fun w => host_congr c C nm Mac F expandA dg x fun e => by
      simp only [if_neg (show s.length ≠ k from fun b => a ⟨e, b⟩)]
  obtain ⟨e, rfl⟩ := a
  refine .inr ⟨?_, fun w => leaves_mono (host_length c C nm Mac F expandA dg _ x s) fun y h => by
    rw [e] at h; simp at h; omega⟩
  obtain ⟨ρ, rfl⟩ : ∃ ρ, x = .inr (.start ρ) := by
    rcases x with _ | _ | _ | _ | _ | _ | _ <;> first | exact ⟨_, rfl⟩ | cases e
  simp only [hostOn, if_true, Functor.map_map, ← hf]
  simp only [map_eq_pure_bind]
  exact (draws_same _).trans ((put_same i _).symm.trans ((Prog.Same.sample_swap _ _ _).trans
    (Prog.Same.right _ fun w => (draws_same _).symm)))
theorem early_left (B : Adversary G κ Yb α) : (B.serve (hostOn c C nm Mac F expandA dg fun _ => draws) []).Same
    (sample (unif (Draws κ)) >>= fun w => B.serve (hostOn c C nm Mac F expandA dg (plant c K w)) []) := by
  have n : c + 1 ≠ c + 2 := (by decide : ∀ c : Party, c + 1 ≠ c + 2) c
  have a := plant_one c C nm Mac F expandA dg (fun _ v => v) (c + 1) (K (c + 1)) (fun _ _ => rfl) B
  simp only [id_map'] at a
  refine a.trans ((Prog.Same.right _ fun w => (plant_one c C nm Mac F expandA dg
    (fun m v => if m = K (c + 1) then put (c + 1) w v else v) (c + 2) (K (c + 2)) (fun w' v => ?_) B).trans
      (Prog.Same.right _ fun w' => .of_eq ?_)).trans (put_same (c + 2) _))
  · split
    exacts [put_comm n .., rfl]
  refine congrArg (fun new => B.serve (hostOn c C nm Mac F expandA dg new) []) (funext fun s => ?_)
  refine congrArg (· <$> draws) (funext fun v => ?_)
  obtain ⟨n₁, n₂, n₃, -, -, all⟩ := Control.parties c
  refine Prod.ext (funext fun j => ?_) (Prod.ext (funext fun j => ?_) ?_)
  iterate 2
    · rcases all j with rfl | rfl | rfl <;> split_ifs <;> simp [planted, put, *, Ne.symm] <;> (intro; omega)
  split_ifs <;> rfl

/-! ## The reduction -/

theorem serve_oracle (new) (p : OProg G κ α) (t : Wired G κ Yb L) :
    (p.via (oracle (X := Wire.Ask G κ Yb) (RX := Wire.Ask.Reply))).serve (wireOn c C nm Mac F expandA new) t = (·, t) <$> p := by
  rw [serve_via]
  simp only [oracle, serve_call, wireOn]
  rw [serve_still, via_self]
theorem others_eq (new : OProg G κ (Draws κ)) (x) (u : Both G κ Yb L) : (fun r => (r.1.1, r.1.2, r.2)) <$>
    (others c C nm Mac F expandA dg K x u.1).serve (wireOn c C nm Mac F expandA fun _ => new) u.2 =
      sideOn c C nm Mac F expandA dg K new x u := by
  obtain ⟨⟨s, z⟩, t⟩ := u
  have own (x) (z : Party → Option (Sent G κ)) (t : Wired G κ Yb L) : (fun r => (r.1.1, r.1.2, r.2)) <$>
      ((fun y => (y.1, y.2, z)) <$> host (X := Wire.Ask G κ Yb) (RX := Wire.Ask.Reply) c C nm Mac F expandA dg x s).serve
        (wireOn c C nm Mac F expandA fun _ => new) t = alone c C nm Mac F expandA dg x ((s, z), t) := by
    rw [host_eq, serve_map, serve_oracle, Functor.map_map, Functor.map_map]; rfl
  rcases x with x | ρ | ⟨k, i, bad, peer, d, src, xs⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩ | ⟨k, i⟩
  · exact own ..
  · simp only [others, sideOn]
    by_cases h : s.length = min (K (c + 1)) (K (c + 2))
    · simp only [if_pos h, if_pos (show s.length = low c K from h), outerCall, serve_seq, serve_call, map_bind, Functor.map_map]
      rw [wireOn, bind_map_left]
      exact congrArg _ (funext fun v => congrArg _ (funext fun a => congrArg _ (funext fun b => own ..)))
    · simp only [if_neg h, if_neg (show ¬ s.length = low c K from h)]
      exact own ..
  · simp only [others, sideOn]
    rcases s[k]? with _ | r
    · rfl
    dsimp only
    by_cases h : k ≠ K i ∨ i = c ∨ (r.run.party i).done
    · simp only [if_pos h]
      exact own ..
    simp only [if_neg h]
    by_cases z : (r.run.party i).stage = 0
    · simp only [if_pos z, pure_bind, serve_map, serve_oracle, Functor.map_map]
    · simp only [if_neg z, outerCall, serve_seq, serve_call, map_bind, serve_map, serve_oracle, Functor.map_map]
      rfl
  iterate 3
    simp only [others, sideOn]
    by_cases h : k = K i ∧ k < s.length
    · simp only [if_pos h]
      rfl
    · simp only [if_neg h]
      exact own ..
  exact own ..
theorem side_eq (B : Adversary G κ Yb Prop) : Wire.realPr C nm Mac F c expandA (onePair c C nm Mac F expandA dg K B) =
    (Env.random Call.law).Pr ((fun y => y.1 ∧ Clean c (y.2.1.1.map Run.note) K) <$>
      B.serve (sideOn c C nm Mac F expandA dg K draws) (([], fun _ => none), [])) := by
  rw [wire_realPr_eq, onePair, serve_map, serve_serve_pair, Functor.map_map, Functor.map_map,
    funext₂ (others_eq c C nm Mac F expandA dg K draws)]
theorem side_congr (new new' : OProg G κ (Draws κ)) (x) {u : Both G κ Yb L} (e : isStart x → u.1.1.length ≠ low c K) :
    sideOn c C nm Mac F expandA dg K new x u = sideOn c C nm Mac F expandA dg K new' x u := by
  rcases x with x | ρ | ⟨k, i, bad, peer, d, src, xs⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩ | ⟨k, i⟩
  case inr.start => simp only [sideOn, if_neg (e rfl)]
  all_goals rfl
theorem side_length (new : OProg G κ (Draws κ)) (x) (u : Both G κ Yb L) :
    Leaves (fun y => y.2.1.1.length = u.1.1.length + (isStart x).toNat) (sideOn c C nm Mac F expandA dg K new x u) := by
  have own (x) (z t) : Leaves (fun y => y.2.1.1.length = u.1.1.length + (isStart x).toNat)
      (alone c C nm Mac F expandA dg x ((u.1.1, z), t)) := leaves_map _ (host_length c C nm Mac F expandA dg _ x u.1.1)
  have any {β γ : Type} {P : γ → Prop} (p : OProg G κ β) {f : β → OProg G κ γ} (h : ∀ a, Leaves P (f a)) : Leaves P (p >>= f) :=
    leaves_bind (leaves_all (P := fun _ => True) (fun _ => trivial) p) fun a _ => h a
  rcases x with x | ρ | ⟨k, i, bad, peer, d, src, xs⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩ | ⟨k, i⟩
  · exact own ..
  · simp only [sideOn]
    split
    exacts [any _ fun _ => any _ fun _ => any _ fun _ => own .., own ..]
  · simp only [sideOn]
    split
    · rfl
    split
    exacts [own .., any _ fun _ => leaves_map _ (leaves_all (fun _ => List.length_set) _)]
  iterate 3
    simp only [sideOn]
    split
    · rfl
    · exact own ..
  exact own ..
theorem early_right (B : Adversary G κ Yb α) (u : Both G κ Yb L) : (B.serve (sideOn c C nm Mac F expandA dg K draws) u).Same
    (sample (unif (Draws κ)) >>= fun w => B.serve (sideOn c C nm Mac F expandA dg K (pure w)) u) := by
  refine early_run _ (fun u => u.1.1.length ≤ low c K) (fun x u h => ⟨fun w => ?_, ?_⟩) (fun x u _ => ?_) B u
  · exact side_congr c C nm Mac F expandA dg K _ _ x fun _ => by omega
  · exact leaves_mono (side_length c C nm Mac F expandA dg K _ x u) fun y e => by omega
  by_cases a : isStart x ∧ u.1.1.length = low c K
  swap
  · exact .inl fun w => side_congr c C nm Mac F expandA dg K _ _ x fun e b => a ⟨e, b⟩
  obtain ⟨e, l⟩ := a
  refine .inr ⟨?_, fun w => leaves_mono (side_length c C nm Mac F expandA dg K _ x u) fun y h => by
    rw [e] at h; simp at h; omega⟩
  obtain ⟨ρ, rfl⟩ : ∃ ρ, x = .inr (.start ρ) := by
    rcases x with _ | _ | _ | _ | _ | _ | _ <;> first | exact ⟨_, rfl⟩ | cases e
  simp only [sideOn, if_pos l, pure_bind]
  exact draws_same _
end Nunatak.Engine.Keygen.Bind

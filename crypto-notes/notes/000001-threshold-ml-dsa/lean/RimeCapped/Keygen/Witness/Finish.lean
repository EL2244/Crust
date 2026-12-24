import RimeCapped.Keygen.Witness.FinishSeal
/-! # Honest key generation finishes -/
noncomputable section
namespace RimeCapped.Keygen.Finish
open Classical Finset Function Common Common.Hop Hops.Shell Hops.Shell.Four
variable {G : Setting} {T : Signer G} {τ : (z : Ora T) → z.Ans} {α : Type}

theorem tries_check {key sid C} : ∀ {l seen y}, eval τ (pieceTries (T := T) key sid C l seen).run = some y → ∃ s ∈ y.1.2, G.check y.2 s
  | [], _, _, h => by simp [pieceTries] at h
  | _ :: l, _, _, h => by
    rw [pieceTries] at h
    simp only [eval_optionBind, eval_H, Option.bind_some, eval_need, eval_ite, eval_optionPure] at h
    obtain ⟨E, -, h⟩ := Option.bind_eq_some_iff.1 h
    split_ifs at h with c
    · cases h; exact ⟨_, by simp, c⟩
    · exact tries_check h
theorem tries_first {key sid C r l seen E} (a : G.draw (G.W.prf.use key (.piece (τ (.h (.piece sid C r))))) = some E)
    (b : G.check E (G.samples (G.W.prf.use key (.check (τ (.h (.check sid C r))))))) : eval τ (pieceTries (T := T) key sid C (r :: l) seen).run ≠ none := by
  rw [pieceTries]
  simp only [eval_optionBind, eval_H, Option.bind_some, eval_need, eval_ite, eval_optionPure, a, if_pos b]; nofun
theorem piece_first {x sid C E} (a : ∀ r, G.draw (G.W.prf.use (τ (.h (.pieceKey x sid C))) (.piece (τ (.h (.piece sid C r))))) = some E)
    (b : ∀ r, G.check E (G.samples (G.W.prf.use (τ (.h (.pieceKey x sid C))) (.check (τ (.h (.check sid C r))))))) :
    ¬ Gives τ (piece x sid C) none := fun g => by
  have := (gives_eval (nd_piece x sid C)).1 g
  rw [piece, eval_optionBind, eval_H, Option.bind_some, List.finRange_succ] at this
  exact tries_first (a _) (b _) this.symm
theorem read_all {f : Party G → Option α} {v : Party G → α} (e : ∀ i, f i = some (v i)) (o) (h : Gives τ (every fun i => need (f i)) o) : o = some v :=
  gives_all (fun i _ h => ((gives_eval (nd_need _)).1 h).trans (e i)) h
theorem turn_all {p seed a r} {b : Party G → Run G} {v : Party G → Message G × Option (Run G)} (e : ∀ i, a i = some (b i))
    (e' : ∀ i, eval τ ((b i).step p (seed i) i (r i)).run = some (v i)) (o) (h : Gives τ (turn p seed a r) o) : o = some v :=
  gives_all (fun i _ h => ((gives_eval (noDraw_optionBind (nd_need _) fun _ => nd_step ..)).1 h).trans (by
    rw [eval_optionBind, eval_need, e]; exact e' i)) h

theorem ends : Ends := by
  intro ρ S W D τ p seed j₀ w c k o h
  have st (i o) := Rite.started ⟨τ, p, seed, fun _ => 0⟩ i (o := o)
  obtain ⟨m₁, a, h⟩ := (gives_bind h).resolve_left fun x => by
    rcases gives_every x.1 with ⟨-, i, y⟩ | ⟨_, ⟨⟩, -⟩
    obtain ⟨_, ⟨⟩⟩ := st i _ y
  rcases gives_every a with ⟨⟨⟩, -⟩ | ⟨_, ⟨⟩, a⟩
  choose r hr using fun i => st i _ (a i)
  let d : Rite S W D := ⟨τ, p, seed, r⟩
  obtain rfl : m₁ = fun i => (.one (d.e₁ i), d.a₁ i) := funext fun i => Option.some.inj (hr i)
  obtain ⟨s, hs⟩ := d.signed k "round" d.entry fun _ => w.round ..
  obtain ⟨s', hs'⟩ := d.signed k "certify" d.certified fun _ => w.certify ..
  unfold rounds at h
  replace h := gives_then (read_all (v := d.e₁) fun _ => rfl) h
  replace h := gives_then (turn_all (fun _ => rfl) fun i => d.one_eq i hs) h
  replace h := gives_then (read_all (v := (d.e₂ · s)) fun _ => rfl) h
  replace h := gives_then (turn_all (fun _ => rfl) fun i => d.two_eq i w c hs) h
  replace h := gives_then (read_all (v := fun i => (d.e₃ i, (above i).map fun j => (d.out i j).1)) fun _ => rfl) h
  replace h := gives_then (turn_all (fun _ => rfl) fun i => d.three_eq i w) h
  replace h := gives_then (read_all (v := d.e₄) fun _ => rfl) h
  replace h := gives_then (turn_all (fun _ => rfl) fun i => d.four_eq i c hs') h
  replace h := gives_then (read_all (v := fun i => (d.vw₄, d.pub, d.box i, s' i)) fun _ => rfl) h
  choose y hy hy' using fun i => d.recover_eq i c hs'
  refine ⟨y, gives_all (fun i _ x => ((gives_eval (nd_recover ..)).1 x).trans (hy i)) h, fun i => ?_⟩
  have e := d.drawn c (rest S W i)
  rw [hy' i _ (mem_held.2 (by simp [rest]))]
  refine ⟨_, _, _, (gives_eval (nd_piece ..)).2 e.symm, ?_⟩
  rw [piece, eval_optionBind, eval_H, Option.bind_some] at e
  exact tries_check e

/-- A table with ones where zeros are tested, and with the given values where the primitives read it. -/
def table (x : Key → Key) (rnd m key : Key) (u u' d lab lab' : Dig) : (z : Ora T) → z.Ans
  | .h (.dealDraw _ (.opening _)) => 1 | .h (.image ..) => (0, 1) | .h (.box ..) => 1
  | .h (.identity s) => x s | .h (.round ..) => u | .h (.certify ..) => u' | .h (.draw _ _ .sig) => rnd
  | .h (.draw _ _ .kem) => d | .h (.draw _ _ (.m ..)) => m
  | .h (.pieceKey ..) => key | .h (.piece ..) => lab | .h (.check ..) => lab'
  | z => z.law.support_nonempty.some
theorem table_mem {x rnd m key u u' d lab lab'} (z : Ora T) : table x rnd m key u u' d lab lab' z ∈ z.law.support := by
  unfold table; split <;> first | exact PMF.mem_support_uniformOfFintype _ | exact Set.Nonempty.some_mem _
theorem met : Met := fun ρ S D => by
  constructor
  · rintro W ⟨⟨x, inj, u, u', rnd, s⟩, ⟨d, m, o⟩, key, lab, lab', E, e, c⟩
    obtain ⟨f, own, mem⟩ : ∃ f : Key → Key, (∀ i, f (x i) = x i) ∧ ∀ k, ∃ i, x i = f k :=
      ⟨fun k => if ∃ i, x i = k then k else x W.h, fun i => if_pos ⟨i, rfl⟩, fun k => by
        beta_reduce; split_ifs with h
        exacts [h, ⟨_, rfl⟩]⟩
    refine ⟨table f rnd m key u u' d lab lab', ⟨[], fun i => (W.identity.gen (x i)).1⟩, x,
      ⟨fun k _ _ _ _ _ _ => let ⟨i, h⟩ := mem k; (h ▸ (s i).1 : Signs _ (f k) _ u rnd), fun k _ _ _ _ _ => let ⟨i, h⟩ := mem k;
        (h ▸ (s i).2 : Signs _ (f k) _ u' rnd), fun _ _ _ _ _ _ => o⟩,
      ⟨fun y sid C' => piece_first (E := E) (fun _ => e) fun _ => c, fun _ _ => ?_, fun _ _ _ _ => ?_, fun _ _ => ?_⟩,
      fun i => congrArg (fun k => (W.identity.gen k).1) (own i).symm, inj, table_mem⟩
    · exact fun z => by simpa [table] using congrFun z 0
    · exact fun z => by simpa [table] using congrFun z 0
    · simp only [table, B.bytes]
      rw [List.head?_eq_getElem?, List.getElem?_ofFn]
      split
      exacts [fun z => absurd (Option.some.inj z) (by decide : (1 : Fin 256) ≠ 0), nofun]
  rintro C h a b n ⟨x, E, e, t, c⟩
  refine ⟨⟨Key, Key, Unit, fun k => (k, k), fun _ _ _ _ => some (), fun _ _ _ _ => true⟩,
    ⟨Unit, Unit, Unit, fun _ => ((), ()), fun _ => true, fun _ _ => ((), 0), fun _ _ => 0⟩,
    fun _ u n _ => if u = 7 then x (.ofNat _ n) else t (.ofNat _ (n / 3)) (.ofNat _ n),
    ⟨fun i _ => i.castLE n, fun _ _ z => Fin.castLE_injective n (congrFun z 0), 0, 0, 0, fun _ => ⟨⟨(), rfl, rfl⟩, (), rfl, rfl⟩⟩, ⟨0, 0, rfl, rfl⟩, 0, 0, 0, E, ?_, ?_⟩
  · refine Eq.trans (congrArg S.piece (funext fun n => ?_)) e
    simp [Prf.use]
  · refine (congrArg (ρ.check E) (funext fun s => congrArg S.pair (funext fun k => ?_))).mpr c
    have := k.2
    simp only [Prf.use, Nat.reduceEqDiff, if_false]
    congr 1 <;> refine Fin.ext ?_ <;> simp only [Fin.val_ofNat] <;> omega
end RimeCapped.Keygen.Finish

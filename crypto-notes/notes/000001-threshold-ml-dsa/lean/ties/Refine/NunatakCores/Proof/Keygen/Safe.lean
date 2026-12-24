import Refine.NunatakCores.Proof.Keygen.Engine
import Refine.SeedEngine.Proof.Run.SafeReach
/-! # No message makes a holder read what is not there -/
noncomputable section
namespace Refine.NunatakCores.Keygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Classical
open Refine.NunatakCores.Proof Refine.SeedEngine.Batch.Proof
open seed_engine (Abort)
open seed_engine.program (Plan Wire Public Form Family)
open seed_engine.keys (Terms Keys)
open nunatak_cores.profile (Profile)
open Common (Bytes)
open Fips204 (Rq ml65 real expandA matrixVectorNTT ntt intt)
open Refine.Mldsa (vq rq AllRed IsMatrix used matrixOf)
open Build (word set vec)
open Refine.SeedEngine.Batch.Proof.Safe

theorem lift_list {α β : Type} {f : α → β} {p : α → Prop} (h : ∀ y, ∃ a, p a ∧ f a = y) (l : List β) (hl : l.length < 2 ^ 32) :
    ∃ v : alloc.vec.Vec α, (∀ a ∈ v.val, p a) ∧ v.val.map f = l := by
  refine ⟨.from (l.map fun y => (h y).choose) (by have := @usize_big; simp; omega), ?_, ?_⟩ <;> rw [alloc.vec.Vec.from_val]
  · intro a ha
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 ha
    exact (h y).choose_spec.1
  · rw [List.map_map]
    exact (List.map_congr_left fun y _ => (h y).choose_spec.2).trans (List.map_id _)
theorem word32 {n : ℕ} (h : n < q) : (⟨BitVec.ofNat 32 n⟩ : U32).val = n := u32_mk_val n (h.trans (by norm_num))
theorem is_residues (m : ℕ) (l : List Fq) (hl : l.length < 2 ^ 32) : ∃ d, IsVec m m .Residue l.length d (.q l) := by
  obtain ⟨v, h1, h2⟩ := lift_list (f := res) (p := fun a => a.val < q)
    (fun y => ⟨⟨BitVec.ofNat 32 y.val⟩, by rw [word32 y.val_lt]; exact y.val_lt, by rw [res, word32 y.val_lt, ZMod.natCast_zmod_val]⟩) l hl
  exact ⟨.Residues v, rfl, by rw [← h2, List.length_map], h1, h2⟩
theorem is_fs (m : ℕ) (l : List F) (hl : l.length < 2 ^ 32) : ∃ d, IsVec m m .F l.length d (.f l) := by
  obtain ⟨v, h1, h2⟩ := lift_list (f := elF) (p := fun a => Red a.val) (fun y => by
    obtain ⟨a, h1, h2, h3⟩ := exists_fOf y
    have e : nats (a.map fun n => (⟨BitVec.ofNat 32 n⟩ : U32)) = a := by
      rw [nats, List.map_map]
      exact (List.map_congr_left fun n hn => word32 (h2 n hn)).trans (List.map_id _)
    refine ⟨.from (a.map fun n => ⟨BitVec.ofNat 32 n⟩) (by simpa using h1), fun x hx => ?_, ?_⟩
    · rw [Array.from_val] at hx
      exact h2 _ (e ▸ List.mem_map_of_mem hx)
    · rw [elF, Array.from_val, e, h3]) l hl
  exact ⟨.F v, rfl, by rw [← h2, List.length_map], h1, h2⟩
theorem bind_fine {α β : Type} {m : Halts α} {f : α → Halts β} (h : m ≠ .error .missing) (hf : ∀ a, m = .ok a → f a ≠ .error .missing) :
    m >>= f ≠ .error .missing := by
  cases m with
  | error e => exact fun c => h (by cases c; rfl)
  | ok a => exact hf a rfl
theorem need_fine {p : Prop} (h : p) : need p ≠ .error .missing := by rw [need, if_pos h]; exact fun c => nomatch c
theorem source_stands {P : Plan} {w r ring c family known} (hw : IsWire P w ring c) (h : Source P w family known) :
    StandsBy P w r ∧ DrawnFrom P w .Source := by
  obtain ⟨h1, h2, -, G, a, h3, h4, -⟩ := h
  exact ⟨⟨hw.1, by omega, fun s hs => ⟨fun _ => (h1.2 s hs).1, by simp [(h1.2 s hs).2]⟩, fun _ _ _ => .inl ⟨G, a, .inl h3, h4⟩⟩, G, a, .inl h3, h4⟩

variable (W : Words64) {aes : Cipher} {p : Profile} {t : Terms} {N : Names} {P : Plan} (F : Facts p t P N) {j : ℕ} (hj : j < p.n.val)
/-- What holds for the run of holder j. -/
def Fine (aes : Cipher) (P : Plan) (j : ℕ) (y : Party) : Prop := Reached aes y ∧ y.plan = P ∧ y.me = j
section
variable {y : Party} (h : Fine aes P j y) (s : y.stage ≠ .Joined) (s' : y.stage ≠ .Stopped)
include W F hj h s s'
theorem source_there {w ring c family known} (hw : IsWire P w ring c) (hr : ring ≠ .Bit) (hs : Source P w family known) :
    (y.mem.points w).There := by
  obtain ⟨h, rfl, rfl⟩ := h
  obtain ⟨G, a, e, -⟩ := (source_stands (r := 0) hw hs).2
  exact reached_points W h s s' (by simp [Party.Prepares, F.parties.1, hj]) hs.1.1 (source_stands hw hs).1 (.inl ⟨G, a, e⟩) (.inl (hw.2.1 ▸ hr))
theorem kept_there {w ring c r} (hw : IsWire P w ring c) (hr : ring ≠ .Bit) (hs : KeptAt P w r) (d : r ≤ y.done) : (y.mem.points w).There := by
  obtain ⟨h, rfl, rfl⟩ := h
  exact reached_points W h s s' (by simp [Party.Prepares, F.parties.1, hj]) hs.1.1
    ⟨hw.1, hs.2.2.1 ▸ d, fun s hs' => ⟨fun _ => (hs.1.2 s hs').1, by simp [(hs.1.2 s hs').2]⟩, fun _ _ e => e.elim (fun e => nomatch hs.2.1.symm.trans e) fun e => nomatch hs.2.1.symm.trans e⟩ (.inr hs.2.1) (.inl (hw.2.1 ▸ hr))
omit F hj in
theorem open_there {u ring c r} (hu : OpenAt P u ring c r) (d : r ≤ y.done) : (y.mem.publics u).There := by
  obtain ⟨h, rfl, rfl⟩ := h
  obtain ⟨-, i, hi, -, hm, e, hr⟩ := hu
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 e
  exact reached_public W h s s' hi (hr ▸ d) (.inl hm) hv
omit F hj in
theorem value_there {w ring c family v} (hw : IsWire P w ring c) (hs : Source P w family (2 ^ v)) : (y.mem.values w).There ↔ v = j := by
  obtain ⟨h, rfl, rfl⟩ := h
  have k : Knows y.plan w y.me ↔ v = y.me := by simp [Knows, hs.2.2.1, Nat.testBit_two_pow]
  exact ⟨fun t => k.1 (reached_knows W h s s' hw.1 t), fun e => reached_values W h s s' hs.1.1 hw.1 (source_stands (r := 0) hw hs).2 (k.2 e)⟩
end
include W F hj
theorem middle_fine {x : Holder} {y : Party} (h : Fine aes P j y) (s : y.stage = .Ready) :
    let m := if y.done = 2 then parts N x y else if y.done = 3 then side N x y else pure (.ok y, x)
    m ≠ .error .missing ∧ Always m fun c => c.2.waiting = x.waiting ∧ ∀ z, c.1 = .ok z → Fine aes P j z := by
  have s1 : y.stage ≠ .Joined := by simp [s]
  have s2 : y.stage ≠ .Stopped := by simp [s]
  have may {w ring c r} (hw : IsWire P w ring c) (hg : GivenAt P w r) (d : y.done = r) : y.MayGive w ring c := by
    obtain ⟨-, rfl, -⟩ := h
    exact ⟨hw, hg.1, .inl s, by rw [hg.2.1, d]⟩
  dsimp only
  split_ifs with c2 c3
  · have m := may F.scaled.1 F.scaled.2 c2
    refine ⟨bind_fine (need_fine ⟨source_there W F hj h s1 s2 F.a.1 (by simp) F.a.2, kept_there W F hj h s1 s2 F.squares.1 (by simp) F.squares.2
      (by omega), open_there W h s1 s2 F.cubes (by omega), m⟩) fun _ _ c => (nomatch c), .any fun _ => .pure ?_⟩
    split
    · exact ⟨rfl, fun _ e => nomatch e⟩
    refine ⟨rfl, fun z e => ?_⟩
    cases e
    obtain ⟨d, hd⟩ := is_fs (Batch.deg y.plan) ((List.range 256).map (scaledF _ _)) (by simp)
    rw [List.length_map, List.length_range] at hd
    exact ⟨.gift _ _ h.1 (.give _ _ _ d _ m hd (by simp [Vec.There]) nofun), h.2⟩
  · have m := may F.side.1 F.side.2 c3
    refine ⟨bind_fine (need_fine ⟨open_there W h s1 s2 F.rho (by omega), m⟩) fun _ _ c => (nomatch c), .any fun _ => .pure ?_⟩
    split
    · exact ⟨rfl, fun _ e => nomatch e⟩
    refine ⟨rfl, fun z e => ?_⟩
    cases e
    rename_i A _
    have len : (image A x.s₁ x.s₂).length = 1536 := by simp [image, List.length_flatMap]
    obtain ⟨d, hd⟩ := is_residues (Batch.deg y.plan) (image A x.s₁ x.s₂) (by omega)
    exact ⟨.gift _ _ h.1 (.give _ _ _ d _ m (len ▸ hd) (by simp [Vec.There]) nofun), h.2⟩
  · exact ⟨fun c => (nomatch c), .pure ⟨rfl, fun z e => by cases e; exact h⟩⟩
/-- What holds for a holder that has started. -/
def Started (aes : Cipher) (P : Plan) (j : ℕ) (x : Holder) : Prop := (∀ w ∈ x.waiting, w.2 = P) ∧
  ∀ y ∈ x.run, Fine aes P j y ∧ (y.stage = .Verdict → y.done = rounds P)
theorem round_fine {x : Holder} {y : Party} {k : Keys} (hk : Either k) (h : Fine aes P j y) (hw : x.waiting = none) (b : Slice U8) :
    round aes k N x y (bytes b.val) ≠ .error .missing ∧ Always (round aes k N x y (bytes b.val)) fun a => Started aes P j (ends a).2 := by
  have gone {e} {x : Holder} (hw : x.waiting = none) : Started aes P j (ends (.error e, x)).2 :=
    ⟨fun w e => (by rw [show (ends _).2.waiting = x.waiting from rfl, hw] at e; cases e), fun _ e => nomatch e⟩
  have last (c : Turn Party) (hc : c.2.waiting = x.waiting ∧ ∀ z, c.1 = .ok z → Fine aes P j z) : let m : Halts (Turn Bytes) := match c.1 with
      | .error e => pure (.error e, c.2)
      | .ok y => do
        let d ← y.send aes k
        pure (d.1, { c.2 with run := some d.2 })
    m ≠ .error .missing ∧ Always m fun a => Started aes P j (ends a).2 := by
    dsimp only
    split
    · exact ⟨fun c => (nomatch c), .pure (gone (hc.1.trans hw))⟩
    rename_i z e
    obtain ⟨f1, f2, f3⟩ := hc.2 z e
    refine ⟨bind_fine (send_fine W (reached_good W f1)).1 fun _ _ c => (nomatch c),
      .bind (fun d => z.send aes k = .ok d) (fun _ e => e) fun ⟨o, z'⟩ e => .pure ?_⟩
    cases o with
    | error _ => exact gone (hc.1.trans hw)
    | ok v =>
      obtain ⟨⟨⟨r1, r2⟩, r3⟩, r4⟩ := send_rests aes k z _ e
      refine ⟨fun w e => (by rw [show (ends _).2.waiting = c.2.waiting from rfl, hc.1, hw] at e; cases e), ?_⟩
      rintro _ ⟨⟩
      refine ⟨⟨.send z k _ f1 hk e, r1.trans f2, r2.trans f3⟩, fun s => ?_⟩
      have := r4 v rfl
      rw [show z'.stage = _ from s] at this
      split_ifs at this with c
      exact r3.trans (f2 ▸ c)
  have rest (a : Move Unit) (e : y.take aes k (bytes b.val) = .ok a) : let m : Halts (Turn Bytes) := match a.1 with
      | .error e => pure (.error e, x)
      | .ok _ => (if a.2.done = 2 then parts N x a.2 else if a.2.done = 3 then side N x a.2 else pure (.ok a.2, x)) >>= fun c => match c.1 with
        | .error e => pure (.error e, c.2)
        | .ok y => do
          let d ← y.send aes k
          pure (d.1, { c.2 with run := some d.2 })
    m ≠ .error .missing ∧ Always m fun a => Started aes P j (ends a).2 := by
    dsimp only
    split
    · exact ⟨fun c => (nomatch c), .pure (gone hw)⟩
    rename_i o
    obtain ⟨⟨r1, r2⟩, r3⟩ := take_stays aes k y _ a e
    have := middle_fine W F hj (x := x) (y := a.2) ⟨.take y k b a h.1 hk e, r1.trans h.2.1, r2.trans h.2.2⟩ (r3 o)
    exact ⟨bind_fine this.1 fun c e => (last c (this.2 c e)).1, .bind _ this.2 fun c hc => (last c hc).2⟩
  have eq : round aes k N x y (bytes b.val) = (y.take aes k (bytes b.val) >>= fun a : Move Unit => match a.1 with
      | .error e => pure (.error e, x)
      | .ok _ => (if a.2.done = 2 then parts N x a.2 else if a.2.done = 3 then side N x a.2 else pure (.ok a.2, x)) >>= fun c => match c.1 with
        | .error e => pure (.error e, c.2)
        | .ok y => do
          let d ← y.send aes k
          pure (d.1, { c.2 with run := some d.2 })) := by
    unfold round
    congr 1
    funext ⟨o, z⟩
    cases o
    · rfl
    · dsimp only; split_ifs <;> rfl
  rw [eq]
  exact ⟨bind_fine (take_fine W (reached_good W h.1) _).1 fun a e => (rest a e).1,
    .bind (fun a => y.take aes k (bytes b.val) = .ok a) (fun _ e => e) fun a e => (rest a e).2⟩
theorem step_fine (ok : RunOk P) (flow : FlowOk P) {x : Holder} {k : Keys} {setup : Bytes} (hk : Either k) (me : Seal.delta k = setup → k.me.val = j)
    (h : Started aes P j x) (b : Slice U8) : step aes k N x setup (bytes b.val) ≠ .error .missing ∧
      Always (step aes k N x setup (bytes b.val)) fun a => Started aes P j a.2 := by
  have both {m : Halts (Turn Bytes)} (h : m ≠ .error .missing ∧ Always m fun a => Started aes P j (ends a).2) :
      ends <$> m ≠ .error .missing ∧ Always (ends <$> m) fun a => Started aes P j a.2 := by
    refine ⟨fun c => ?_, .map h.2⟩
    cases m with
    | error e => exact h.1 (by cases c; rfl)
    | ok _ => exact nomatch c
  have gone {e} : Started aes P j (ends (.error e, { x with waiting := none, run := none })).2 := ⟨fun _ e => (nomatch e), fun _ e => nomatch e⟩
  refine both ?_
  split_ifs with c
  · exact ⟨fun c => (nomatch c), .pure gone⟩
  split
  · rename_i w hw
    refine ⟨fun c => (nomatch c), .pure ?_⟩
    unfold join
    split
    · exact gone
    rename_i q hq
    split_ifs
    · exact gone
    split
    · exact gone
    rename_i a e
    refine ⟨fun _ e => (nomatch e), ?_⟩
    rintro _ ⟨⟩
    have formed : Formed q := by
      unfold request at hq
      split_ifs at hq with ex
      cases hq
      exact ex.choose_spec.1
    rw [h.1 w hw] at e
    refine ⟨⟨.start k w.1 q (Std.Array.empty U8).to_slice P a.1 a.2 hk ok flow formed.1 ?_, (start_plan k e).1,
      (start_plan k e).2.trans (me (not_not.1 c))⟩, fun s => ?_⟩
    · rwa [show bytes (Std.Array.empty U8).to_slice.val = [] by simp [Std.Array.empty]]
    · unfold Batch.start at e
      split_ifs at e
      cases e; cases s
  · rename_i y _ hy
    exact round_fine W F hj hk (h.2 y hy).1 rfl b
  · exact ⟨fun c => (nomatch c), .pure gone⟩
theorem step_free {x : Holder} {k : Keys} {setup : Bytes} (hk : Either k) (h : Started aes P j x) (b : Slice U8) :
    step aes k N x setup (bytes b.val) ≠ .error .missing := by
  have free {m : Halts (Turn Bytes)} (h : m ≠ .error .missing) : ends <$> m ≠ .error .missing := by
    cases m with
    | error e => exact fun c => h (by cases c; rfl)
    | ok _ => exact fun c => nomatch c
  refine free ?_
  split_ifs
  · exact fun c => nomatch c
  split
  · exact fun c => nomatch c
  · rename_i y _ hy
    exact (round_fine W F hj hk (h.2 y hy).1 rfl b).1
  · exact fun c => nomatch c
theorem finish_fine (ok : RunOk P) {x : Holder} (h : Started aes P j x) (b : Slice U8) : finish N x j (bytes b.val) ≠ .error .missing := by
  unfold finish
  split
  · exact fun c => nomatch c
  rename_i y hy
  obtain ⟨f, v⟩ := h.2 y hy
  split
  · exact fun c => nomatch c
  rename_i last e
  have f' : Fine aes P j (y.finish (bytes b.val)).2 :=
    ⟨.finish y b f.1, (finish_stays y _).1.trans f.2.1, (finish_stays y _).2.trans f.2.2⟩
  have st : (y.finish (bytes b.val)).2.stage = .Passed ∧ (y.finish (bytes b.val)).2.done = rounds P := by
    unfold Party.finish at e ⊢
    rw [ends_fst] at e
    rw [ends_ok e]
    refine ⟨rfl, v ?_⟩
    by_contra c
    dsimp only at e
    rw [if_pos c] at e
    cases e
  have r4 : 4 ≤ rounds P := by
    obtain ⟨-, i, hi, -, -, -, e⟩ := F.t
    exact e ▸ (ok.plain.steps i hi).2.2.2.2.1
  have s1 : (y.finish (bytes b.val)).2.stage ≠ .Joined := by simp [st.1]
  have s2 : (y.finish (bytes b.val)).2.stage ≠ .Stopped := by simp [st.1]
  refine bind_fine (need_fine ⟨⟨open_there W f' s1 s2 F.rho (by omega), open_there W f' s1 s2 F.t (by omega)⟩,
    fun w hw => kept_there W F hj f' s1 s2 (F.sigmas.2 w hw).1 (by simp) (F.sigmas.2 w hw).2 (by omega), fun v hv w hw => ?_⟩) fun _ _ c => nomatch c
  obtain ⟨⟨a1, a2⟩, -, a3⟩ := F.tags.2 v hv
  rcases List.mem_cons.1 hw with rfl | hw
  · exact ⟨source_there W F hj f' s1 s2 a1 (by simp) a2, value_there W f' s1 s2 a1 a2⟩
  · obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hw
    obtain ⟨b1, b2⟩ := a3 (_, s) (List.mk_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hs))
    exact ⟨source_there W F hj f' s1 s2 b1 (by simp) b2, value_there W f' s1 s2 b1 b2⟩

end Refine.NunatakCores.Keygen

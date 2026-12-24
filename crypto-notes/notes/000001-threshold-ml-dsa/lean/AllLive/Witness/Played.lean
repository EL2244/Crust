import AllLive.Witness.Steps
/-! # The game can be played -/
noncomputable section
namespace AllLive.Witness
open Classical Common Common.Hop Function
open Rime.Live (fine)
open Rime.Live.Sign (ev ev_bind ev_each ev_map ev_pure ev_call ev_sample ev_mem mem_unif)
open Finset hiding image
open Shared.Games.Roster.Core.Wit
attribute [local irreducible] Rime.gaussianSample pack unpack Row.Passes Rime.cells Row.choose Row.accept w1Encode
  Common.sampleInBall fine load commit reveal flag respond deal

section
variable {Q Z α β σ : Type} {R : Q → Type} {V : Z → Type} {g : (z : Z) → V z} {h : (x : Q) → σ → Prog Z V (R x × σ)}
/-- The run of `p` under the host `h` takes the state `s` to the result `y`. -/
def Runs (g : (z : Z) → V z) (h : (x : Q) → σ → Prog Z V (R x × σ)) (p : Prog Q R α) (s : σ) (y : α × σ) : Prop := ev g (p.serve h s) = y
theorem Runs.pure {a : α} {s : σ} : Runs g h (pure a) s (a, s) := rfl
theorem Runs.pure' {a b : α} {s : σ} (e : a = b) : Runs g h (Pure.pure a) s (b, s) := e ▸ rfl
theorem Runs.bind {p : Prog Q R α} {f : α → Prog Q R β} {s a t y} (e : Runs g h p s (a, t)) (e' : Runs g h (f a) t y) :
    Runs g h (p >>= f) s y := by
  unfold Runs at *
  rw [bind_eq, Law.serve_bind, ← bind_eq, ev_bind, e]; exact e'
theorem Runs.map {p : Prog Q R α} (f : α → β) {s a t} (e : Runs g h p s (a, t)) : Runs g h (f <$> p) s (f a, t) := e.bind .pure
theorem Runs.call {x : Q} {s y} (e : ev g (h x s) = y) : Runs g h (call x) s y := by
  unfold Runs; rw [← e]; exact (ev_bind g (h x s) _).trans rfl
theorem Runs.each {n : ℕ} {f : Fin n → Prog Q R α} {a : Fin n → α} (S : ℕ → σ) (e : ∀ i, Runs g h (f i) (S i) (a i, S (i + 1))) :
    Runs g h (each n f) (S 0) (a, S n) := by
  induction n generalizing S with
  | zero => rw [Subsingleton.elim a Fin.elim0]; exact .pure
  | succ n ih =>
    rw [← Fin.cons_self_tail a]
    exact (e 0).bind ((ih (fun k => S (k + 1)) fun i => e i.succ).bind .pure)
end

abbrev G₀ : Setting := plain row
abbrev Whole := (G₀.Party → Dig) × Dig × State G₀
def host : (x : Ora row toy ⊕ Req G₀) → Whole → G₀.Code (Reply G₀ x × Whole)
  | .inl z, s => (·, s) <$> call z
  | .inr x, (seeds, bytes, s) => let D (u : Use row) : G₀.Code u.Ans := H (.deal bytes u)
    (fun y => (y.1, seeds, bytes, y.2)) <$> answer (fun i => (toy.gen (seeds i)).1)
      (fun ek => deal D (encapsulate D ek) ek) (fun d i => load d.record i (toy.gen (seeds i)).2) x s
def at' (s : State G₀) : Whole := (seedOf, 0, s)
theorem runs_send {x : Req G₀} {s : State G₀} {y t} (e : ev zeros (answer (G := G₀) seedOf (fun ek => deal (fun u => H (.deal 0 u))
    (encapsulate (fun u => H (.deal 0 u)) ek) ek) (fun d i => load d.record i ()) x s) = (y, t)) :
    Runs zeros host (send x) (at' s) (y, at' t) := .call ((ev_map ..).trans (congrArg (fun y => (y.1, seedOf, 0, y.2)) e))
theorem runs_hash (y s) : Runs zeros host (hash y) s (fine, s) := .call rfl
theorem runs_matrix (x s) : Runs (α := Mat) zeros host (read' (.expandA x)) s (0, s) := .call rfl
theorem runs_group (x s) : Runs (α := Dig) zeros host (read' (.group x)) s (0, s) := .call rfl
theorem runs_pad (a b c d s) : Runs (α := Pad row.bits) zeros host (read' (.commitPad a b c d)) s (0, s) := .call rfl
def loaded (k : ℕ) : State G₀ := ⟨true, some dealt₀, fun i => if i.val < k then some (signer₀ i) else none, [], []⟩
def stages (k : ℕ) (a b : Stage row) : List (Signer row × Stage row) := List.ofFn fun i : Fin 5 => (signer₀ i, if i.val < k then b else a)
def bindings (k : ℕ) : List (Binding G₀) := (((List.finRange 5).take k).map fun i => (i, 0, [], [])).reverse
def state (l : List (Signer row × Stage row)) (k : ℕ) : State G₀ := { loaded 5 with states := l, bound := bindings k }
theorem stages_get (k : Fin 5) (a b) : (stages k a b)[k.val]? = some (signer₀ k, a) := by fin_cases k <;> rfl
theorem run_load (i : Fin 5) : Runs zeros host (send (.load i (dealt₀.parcels i))) (at' (loaded i)) (true, at' (loaded (i + 1))) := by
  refine runs_send ?_
  simp only [answer, loaded]
  rw [if_pos ⟨notMem_empty _, if_neg (lt_irrefl _)⟩, ev_map]
  erw [ev_load]
  refine congrArg (fun s => (true, (⟨true, some dealt₀, s, [], []⟩ : State G₀))) (funext fun j => ?_)
  fin_cases i <;> fin_cases j <;> rfl
theorem run_commit (i : Fin 5) : Runs zeros host (send (.commit i)) (at' (state ((stages 0 (.committed committed₀) .spent).take i) 0))
    (some (0, 0), at' (state ((stages 0 (.committed committed₀) .spent).take (i + 1)) 0)) := by
  refine runs_send ?_
  simp only [answer, state, loaded, if_pos i.2]
  rw [if_pos (by fin_cases i <;> decide), ev_bind, ev_bind]
  erw [ev_commit]
  fin_cases i <;> rfl
theorem run_reveal (i : Fin 5) : Runs zeros host (send (.reveal i [] [] 0 0))
    (at' (state (stages i (.committed committed₀) (.revealed committed₀ session₀)) i))
    (some 0, at' (state (stages (i + 1) (.committed committed₀) (.revealed committed₀ session₀)) (i + 1))) := by
  refine runs_send ?_
  simp only [answer, state, stages_get]
  erw [if_pos (by unfold Room; fin_cases i <;> decide), ev_map, ev_reveal]
  fin_cases i <;> rfl
theorem run_flag (i : Fin 5) : Runs zeros host (send (.flag i 0)) (at' (state (stages i (.revealed committed₀ session₀) (.flagged flagged₀)) 5))
    (some fun _ => true, at' (state (stages (i + 1) (.revealed committed₀ session₀) (.flagged flagged₀)) 5)) := by
  refine runs_send ?_
  simp only [answer, state, stages_get]
  erw [ev_map, ev_flag]
  fin_cases i <;> rfl
theorem run_respond (i : Fin 5) (k) : Runs zeros host (send (.respond i {k})) (at' (state (stages i (.flagged flagged₀) .spent) 5))
    (some fun j => if j = k then some 0 else none, at' (state (stages (i + 1) (.flagged flagged₀) .spent) 5)) := by
  refine runs_send ?_
  simp only [answer, state, stages_get]
  erw [ev_map, ev_respond]
  fin_cases i <;> rfl
def sig₀ : Sig := ⟨take 48 fine, Rime.shiftOf (Rime.cells 0 row.hid (row.opened 0)).shift, fun _ => false⟩
theorem shift_small (κ : Fin 4096) : size (centred (Rime.shiftOf κ)) < 524288 - 196 := by
  refine (Finset.sup_lt_iff (by decide)).2 fun p _ => ?_
  simp only [centred, Rime.shiftOf]
  split_ifs <;> decide +kernel
theorem hint_zero : useHint false 0 = 0 := by decide +kernel
theorem combine_zero (c) (κ : Fin 4096) : Rime.combine 0 0 0 (take 48 fine) c (Rime.shiftOf κ) = some ⟨take 48 fine, Rime.shiftOf κ, fun _ => false⟩ := by
  have a : (Mat.app 0 (Rime.shiftOf κ) - scale c fun i => ((high 0 i).val * 2 ^ 13 : Fq)) = 0 := by
    funext i; simp [Mat.app, scale, ringMul, high_zero]
  simp only [Rime.combine, a, Fin.getElem_fin, Vector.getElem_ofFn, Pi.zero_apply, hint_zero, ne_eq, not_true, decide_false, shift_small,
    implies_true, Bool.false_eq_true, filter_false, card_empty, Nat.zero_le, and_self, if_true]
theorem ends {t : Vec 6 Fq} {x : Pad row.bits} {z : Vec 5 Fq} (ht : t = 0) (hx : x = 0) (hz : z = 0) :
    ((row.choose t (Rime.cells 0 row.hid (row.opened x)) fun _ => sampleInBall fine).bind fun j => Rime.combine 0 t
      ((Rime.cells 0 row.hid (row.opened x)).w1 j) (take 48 fine) (sampleInBall fine)
      (Rime.shiftOf (Rime.cells 0 row.hid (row.opened x)).shift + z)).elim nothing (fun s => ([], [], s)) = ([], [], sig₀) := by
  subst ht hx hz
  rw [choose_zero (ρ := row) (by decide) cells_zero.2 fine_filter, Option.bind_some, cells_zero.1, add_zero, combine_zero, Option.elim_some, sig₀]
theorem run_all : Runs zeros host (coordinator row ⟨0, by decide⟩ (shown (G := G₀) seedOf)) (at' .start)
    (([], [], sig₀), at' (state (stages 5 (.flagged flagged₀) .spent) 5)) := by
  have deal : Runs zeros host (send (.deal fun _ => (0 : Dig))) (at' .start) (some (dealt₀.record, dealt₀.parcels), at' (loaded 0)) := by
    refine runs_send ?_
    simp only [answer, State.start, Bool.false_eq_true, if_false]
    erw [ev_map, ev_deal _ (seedOf_injective (by decide))]; rfl
  refine deal.bind (.bind (.each (fun k => at' (loaded k)) run_load) ?_)
  refine .bind (.each (a := fun _ => (0, 0)) (fun k => at' (state ((stages 0 (.committed committed₀) .spent).take k) 0))
    fun i => .map _ (run_commit i)) ?_
  simp only [sum_const_zero]
  refine .bind (.each (a := 0) (fun k => at' (state (stages k (.committed committed₀) (.revealed committed₀ session₀)) k))
    fun i => .map _ (run_reveal i)) ?_
  refine .bind (.each (fun k => at' (state (stages k (.revealed committed₀ session₀) (.flagged flagged₀)) 5)) run_flag) ?_
  refine .bind (.each (a := fun _ => 0) (fun k => at' (state (stages k (.flagged flagged₀) .spent) 5))
    fun i => .map _ (run_respond i _)) ?_
  refine .bind (runs_matrix ..) (.bind (runs_group ..) (.bind (.each (a := fun _ => 0) (fun _ => _) fun _ => runs_pad ..) ?_))
  refine .bind (.bind (runs_hash ..) (.bind (runs_hash ..) .pure)) (.bind (.each (a := fun _ => (take 48 fine, sampleInBall fine)) (fun _ => _)
    fun _ => .bind (runs_hash ..) (.bind (runs_hash ..) .pure)) ?_)
  have t : scaleUp dealt₀.record.t1 + modq dealt₀.record.t0 = 0 := by funext p; simp [dealt₀, head₀, scaleUp, modq]
  exact .pure' (ends t (by simp) sum_const_zero)
theorem zeros_hash (y : Bytes) : zeros (.inl y) = fine := by simp only [zeros]
def opening : G₀.Code (Input G₀ × Whole) := do
  let seeds ← sample (unif (G₀.Party → Dig)); let bytes ← sample (unif Dig)
  pure (shown fun i => (toy.gen (seeds i)).1, seeds, bytes, .start)
def closing (o : Output) (s : Whole) : G₀.Code Bool := s.2.2.dealt.elim (pure false) fun d => do
  let ok ← accepts fips 55 ⟨d.record.rho, ← H (.expandA d.record.rho), d.record.t1⟩ (format o.1 o.2.1) o.2.2
  pure (decide (ok ∧ ¬ Unbound s.2.2.bound o.1 o.2.1))
theorem signed_eq : signed G₀ = .on Ora.law opening host closing := by
  have e : (game G₀).host = fun x s => lower (host x s) := by
    funext x s; rcases x with z | x <;> rfl
  exact congrArg (fun h => (⟨Whole, _, _, Ora.law, fun _ => lower opening, h, fun o s => lower (closing o s)⟩ :
    Game (Input G₀) (Reply G₀) Output)) e
theorem played : Played := by
  rw [Played, signed_eq]
  refine chance_pos zeros_mem
    ⟨(shown (G := G₀) seedOf, at' .start), _, ⟨_, mem_unif _, _, mem_unif _, rfl⟩, path_iff.2 (run_all ▸ ev_mem zeros _), ?_⟩
  refine path_true (.bind (.call (.bind (can_accepts 0 ?_ (shift_small _) ?_ ?_ fun p hp => .pure (decide_eq_true ⟨hp, fun u => ?_⟩)))))
  · have a (c) : (Mat.app 0 sig₀.z - scale c fun i => (((0 : Vec 6 (Fin 1024)) i).val * 2 ^ 13 : Fq)) = 0 := by
      funext i; simp [Mat.app, scale, ringMul]
    funext i; exact (congrArg (fun v : Vec 6 Fq => useHint false (v i)) (a _)).trans hint_zero
  · exact congrArg (take 48) (zeros_hash _).symm
  · simp [weight, sig₀]
  · obtain ⟨i, -, hi⟩ := u 0
    exact hi (by fin_cases i <;> decide)
end AllLive.Witness

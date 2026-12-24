import KeyMoves.Proof.EngineLaidTabs

/-! # The table with drawn labels laid over it has the law of the plain table -/
noncomputable section
namespace KeyMoves.OnEngine
open Common Common.KeyOnly Finset Function Classical
variable {T : Sorts} {D : Design T} {C : Picks T} {g : ℕ} {π : Plan D g} {k most : ℕ} {ε : ℝ} {α : Type} {S : Set (Serving D g)}
namespace Plan

theorem only_asks {P : Pos T → Prop} {p : Tab T α} (h : Only P p) : Asks P p := by
  induction p with
  | ret a => trivial
  | draw d k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
variable (hH : Injective D.H) (ok : π.Ok C k most ε)
include hH ok
/-- An act reads clear positions, if those under its own label are clear. -/
theorem act_clear {x : Act T} {s : Moves T} (r : Reach D C s.1.1) (h : ∀ y, Touches D x y → π.Clear S (.inl y)) :
    Asks (π.Clear S) ((keyed (ideal D C) x s).via π.atPos) := by
  rw [keyed_ideal]
  refine ((only_asks (ideal_within hH r)).map _).via fun y e => .call (e.elim ?_ (h y))
  rintro ⟨w, e, n⟩ c - d ⟨f, -⟩
  have := ok.number d
  rw [← hH (e.symm.trans f), number_signer n] at this
  cases this
theorem label_clear {w : Serving D g} {m} (h : w ∈ S ∨ ¬ π.Drawn w m) {y : Pos T} {x : Word T} (e : y.2 = D.H x) (n : number x = some (π.label w m)) :
    π.Clear S (.inl y) := fun c a d f => by
  cases ok.same (c' := ⟨w, m⟩) d (hH (e.symm.trans f.1) ▸ n)
  exact h.elim a fun h => h d
theorem free_clear {x : Act T} (h : π.Free S x) (y) (e : Touches D x y) : π.Clear S (.inl y) := by
  cases x <;> try exact e.elim
  case look key x =>
    rintro c a d ⟨f, f' | ⟨rid, X, f'⟩⟩
    · cases e; cases f'
    · have f₀ : D.H x = D.H (π.word c.1 c.2) := (congrArg Prod.snd e).symm.trans f
      exact h c.1 a rid X ((hH f₀).trans (congrArg (π.word c.1) f'))
  case link => exact h.elim
  case stream p su X use =>
    cases use
    case other n => obtain ⟨w, X', rfl⟩ := h; exact label_clear hH ok (m := .probe X') (.inr id) e rfl
    all_goals
      rintro c - d ⟨f, -⟩
      have := ok.number d
      rw [← hH (e.symm.trans f)] at this
      cases this
variable (H : Bytes → Out)
theorem low_clear {P w} (hP : P → w ∈ S) {c : π.Low α} (h : Asks (π.Tame P w) c) {s : Moves T} (r : Reach D C s.1.1) :
    Asks (π.Clear S) (c.serve (π.low C H π.atPos) s) := by
  induction c generalizing s with
  | ret a => trivial
  | draw d k ih => exact fun b => ih b (h b) r
  | ask x k ih =>
    refine Asks.bind' (L := fun o => Reach D C o.2.1.1) ?_ ?_ fun o e => ih o.1 (h.2 _) e
    · rcases x with (z | x) | z
      · trivial
      · obtain ⟨p, m, ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩⟩ := h.1
        · exact act_clear hH ok r fun y e => label_clear hH ok (.inl (hP p)) e rfl
        · exact act_clear hH ok r fun y ⟨_, _, e⟩ => label_clear hH ok (.inl (hP p)) e rfl
      · exact (Asks.call (P := π.Clear S) (x := .inr z) h.1).map _
    · rcases x with (z | x) | z
      · exact r
      · exact leaves_through (leaves_imp (leaves_act s) fun o e => (e.next hH r).reach) _
      · exact leaves_fmap (leaves_any _) fun _ _ => r
variable (Q : ℕ) (key : KeyOnly.Key)
theorem left_clear {v N} {s : π.Left} {c} (a : π.Allowed C v N s.2 c) : Asks (π.Clear (Call.next π s.2.2 c)) (π.left C Q key H π.plainly c s) := by
  refine Asks.map _ ?_
  rcases c with (z | x) | ⟨⟨w, x⟩, _ | y⟩
  · trivial
  · simp only [honest, pass, serve_map, serve_call]
    exact (act_clear hH ok a.1.1 (free_clear hH ok a.2)).map _
  · by_cases c : w ∈ s.2.2
    · exact low_clear hH ok H (fun _ => c) ((move_tame Q key ok ⟨⟨w, x⟩, none⟩ _).map _) a.1.1
    · exact low_clear hH ok H False.elim ((move_hash Q key (a.2.imp_right (·.resolve_right fun e => c e.1)) _).map _) a.1.1
  · exact low_clear hH ok H (fun _ => .inl rfl) ((move_tame Q key ok ⟨⟨w, x⟩, some y⟩ _).map _) a.1.1
omit hH ok in
theorem left_laid (c) (s : π.Left) : π.left C Q key H π.laid c s = (π.left C Q key H π.plainly c s).via (π.route s.2.1.1 (Call.next π s.2.2 c)) := by
  simp only [left, via_map, via_serve]
  congr 2
  funext x m
  rcases x with (z | x) | z
  · rfl
  · simp only [low, via_via, plainly, atPos, via_call, route]
  · simp only [low, via_map, atOwn, via_call, route]
end Plan
open Plan

theorem leftLaid : LeftLaid := fun T D C g π Q key H A k most ε hH hC ok => by
  have c := gates_coupled (v := π.forms.of key.2) (h := under (ro π.ν) (π.left C Q key H π.plainly)) (h' := under (ro π.ν) (π.left C Q key H π.laid))
    (fun s => s.1.2) (fun _ s t => s.1 = t.1 ∧ π.Tabs s.1.2.1.1 s.1.2.2 s.2 t.2) ?_ hH ok Q key.pub (fun _ _ _ _ _ _ m => m) A (gs := {})
    (s := ((π.first key.pub, (({}, {}), 0), ∅), fun _ => none)) (t := ((π.first key.pub, (({}, {}), 0), ∅), fun _ => none)) Inv.first
    ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, nofun, fun _ _ _ => ⟨rfl, fun _ _ => rfl⟩⟩
  · let φ (r : ((Bytes × Sig) × π.Gates) × π.Left × Common.Tab π.ZV) := ind (win key H r.1.1 fun w => (r.2.1.1 w).1.desk.book.signed)
    have := c φ φ (fun _ => ind_le_one _) fun a b ⟨e, _, f, _⟩ => by simp only [φ, e, f, le_refl]
    rw [one_mul, add_zero] at this
    rw [← mean_ind_true, ← mean_ind_true, lazy_eq_lawWith, lazy_eq_lawWith, mean_map, mean_map, onLeft, onLeft]
    exact ((mean_lawWith_map ..).trans (mean_lawWith_serve _ _ _ _ _ fun r => φ (r.1.1, r.1.2, r.2))).trans_le
      (this.trans_eq ((mean_lawWith_map ..).trans (mean_lawWith_serve _ _ _ _ _ fun r => φ (r.1.1, r.1.2, r.2))).symm)
  rintro N c ⟨s, U⟩ ⟨_, U'⟩ a ⟨rfl, t⟩
  have t' : π.Tabs s.2.1.1 (Call.next π s.2.2 c) U U' := by
    rcases c with _ | ⟨⟨w, x⟩, _ | y⟩
    exacts [t, t, t.insert hH ok hC w]
  have sd : ∀ w ∈ Call.next π s.2.2 c, (s.2.1.1.2.seeds (w.1.su D)).isSome := by
    rcases c with _ | ⟨⟨w, x⟩, _ | y⟩
    · exact fun w hw => (a.1.2 w hw).1
    · exact fun w hw => (a.1.2 w hw).1
    · rintro w' (rfl | hw)
      exacts [a.2.2.2.1, (a.1.2 w' hw).1]
  simp only [under, left_laid]
  refine Coupled.map ((t'.run hH ok (left_clear hH ok H Q key a) (left_after Q key H hH ok _ c a.1.1)).mono ?_ le_rfl le_rfl)
  rintro ⟨⟨r, s'⟩, V⟩ ⟨_, V'⟩ ⟨rfl, e, u⟩
  refine ⟨rfl, e, rfl, ?_⟩
  have : Next D C s.2.1.1 s'.2.1.1 ∧ s'.2.2 = Call.next π s.2.2 c := by
    rcases c with (z | x) | y
    · have e : s'.2 = s.2 := e
      rw [e]; exact ⟨.refl a.1.1, rfl⟩
    · exact ⟨e.1.next hH a.1.1, e.2⟩
    · exact ⟨e.1, e.2.2⟩
  show π.Tabs s'.2.1.1 s'.2.2 V V'
  rw [this.2]
  exact u.next ok hC this.1 sd

end KeyMoves.OnEngine

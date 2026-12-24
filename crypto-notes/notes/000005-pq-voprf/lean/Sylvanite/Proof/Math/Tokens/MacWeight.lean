import Meta.Num
import Sylvanite.Proof.Math.Tokens.MacQrom
/-! The classical bound on the MAC, counting only hash queries that start with eight zero bytes. -/
open ENNReal PMF
namespace Sylvanite.Tok.MacRom
open Final Final.Model Sylvanite.Comp Privacy

theorem wZero_pre (k m) : wZero (pre k m) = 1 := if_pos (by simp [Hash.wordAt, pre]; rfl)

def zeros (L : Log Q2 R2) : ℕ := (L.map fun e => Sum.elim wZero (fun _ => 0) e.1).sum

theorem hit_le' (L : Log Q2 R2) : Pr (uniformOfFintype Key) (Hit · L) ≤ zeros L / Fintype.card Key := by
  induction L with
  | nil => rw [pr_eq_zero fun _ _ ⟨_, h⟩ => h rfl]; exact zero_le
  | cons e L ih =>
    obtain ⟨q | q, r⟩ := e
    · have h1 : Pr (uniformOfFintype Key) (fun s => ∃ j, q = pre s j) ≤ wZero q / Fintype.card Key := by
        by_cases c : ∃ s j, q = pre s j
        · obtain ⟨s, j, rfl⟩ := c
          rw [wZero_pre, Nat.cast_one, one_div]
          exact Hidden.pr_unif_unique fun a b ⟨_, h⟩ ⟨_, h'⟩ => (pre_inj (h.symm.trans h')).1
        · rw [pr_eq_zero fun s _ h => c ⟨s, h⟩]; exact zero_le
      refine (Pr_mono _ (F := fun s => (∃ j, q = pre s j) ∨ Hit s L)
        fun s _ ⟨j, h⟩ => if e : pre s j = q then .inl ⟨j, e.symm⟩
          else .inr ⟨j, by rwa [Log.get_cons_ne (by simpa using e)] at h⟩).trans ((Pr_or _ _ _).trans ?_)
      refine (add_le_add h1 ih).trans_eq ?_
      generalize Fintype.card Key = N
      simp [zeros, ENNReal.add_div]
    · refine (Pr_mono _ fun s _ ⟨j, h⟩ => ⟨j, by rwa [Log.get_cons_ne (by simp)] at h⟩).trans (ih.trans_eq ?_)
      generalize Fintype.card Key = N
      simp [zeros]

theorem keyed_le' {α} {c : Comp Q2 R2 α} {T} (hc : c.Cost (Sum.elim wZero fun _ => 0) T) (E : α → Prop) :
    Pr ((uniformOfFintype Key).bind fun k => out D1 (c.subst (keyed k)) []) E ≤
      Pr (out D2 c []) E + T / Fintype.card Key := by
  classical
  rw [pr_bind_ex]
  refine (ex_mono _ fun k _ => (keyed_le_at c k E).trans (Pr_or _ _ _)).trans ?_
  rw [ex_add, ex_const, out, Pr_map]
  gcongr
  simp only [pr_eq_ex (c.run (ro D2) [])]
  rw [Bets.Ex_comm]
  refine ex_le_of_le _ fun o ho => ?_
  rw [← pr_eq_ex]
  refine (hit_le' o.2).trans ?_
  have := Cost.run_measure (h := ro D2) zeros ?_ hc [] o ho
  · gcongr; simpa [zeros] using this
  · rintro (q | j) t o ho <;> rcases mem_support_ro D2 ho with ⟨-, e⟩ | ⟨-, -, e⟩ <;> simp [e, zeros, add_comm]

theorem macAdv_rom' {α} (A : M1.Adv MacQ MacQ.Ans α) {qH qV : ℕ}
    (hH : A.Cost (Sum.elim (Sum.elim M1.cost wZero) fun _ => 0) qH) (hV : Calls A MacQ.wCheck qV) :
    macAdv roMac A ≤ qH / 2 ^ 256 + qV / 2 ^ num(digestBits) := by
  have hc : (A.sim (ideal macTag) {}).Cost (Sum.elim wZero fun _ => 0) qH := by
    refine Cost.sim ?_ hH _
    rintro ((e | q) | (m | ⟨m, t⟩)) s
    · exact e.elim
    · exact (Cost.ask _).map _
    · exact ((Cost.ask _).map _).map _
    · exact ((Cost.ask _).map _).map _
  have h1 := keyed_le' hc fun o => o.2.forged = true
  have h2 := guess_le macTag macTag_le hV [] [] [] fun _ _ => rfl
  have e : withMac roMac A = (uniformOfFintype Key).bind fun k =>
      out D1 ((A.sim (ideal macTag) {}).subst (keyed k)) [] := by
    simp only [withMac, Final.Model.run, out]
    congr 1; funext k; rw [← real_eq]; exact PMF.pure_bind ([] : Log Bytes R1) _
  rw [macAdv, e, add_comm]
  refine h1.trans (add_le_add ?_ (le_of_eq ?_))
  · simp only [guard, forged, out, run_map, PMF.map_comp, Pr_map, pot, List.map_nil, List.sum_nil, zero_add] at h2 ⊢
    exact h2
  · rw [Fintype.card_fun, card_byte, Fintype.card_fin, ← pow_mul, Nat.cast_pow, Nat.cast_ofNat]

end Sylvanite.Tok.MacRom

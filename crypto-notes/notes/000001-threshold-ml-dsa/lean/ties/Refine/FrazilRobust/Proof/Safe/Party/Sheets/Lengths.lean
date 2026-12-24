import Refine.FrazilRobust.Proof.Safe.Party.Sheets.Defs
import Refine.SeedEngineFirm.Proof.Account
import Refine.SeedEngineFirm.Proof.Honest.Account
/-! # Accounts and answers are short -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.FrazilRobust.Proof.Sheets
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.key (Group Share)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes)
open Refine.Frazil.Script (word vec)
open Refine.SeedEngine.Batch Refine.SeedEngineFirm
open seed_engine.program (Plan Wire Public)
open seed_engine.firm.account.sheet (Sheet)
open seed_engine.firm.account.record (Record Sent)
open seed_engine.firm.mirror (Mirror)
open frazil_robust.batch (Layout Opening)
open Refine.SeedEngineFirm.Honest.Account

theorem answered_le {aes b k kid case tail a} {p : Page} (o : p.book.Ok) (c : p.book.Closed) (e : (answered aes b k kid case tail p).run = some (.ok a)) :
    a.length ≤ 1312 * 6 := by
  obtain ⟨s, a1, -, -, -, sm, -, -, -, listed, a4, κ, -, rfl⟩ := (answer_ok o c).1 e
  have hs := shaped a1
  refine (hs.each fun i hi => sum_has _ (hs.lt hi) (hs.listed a4 hi) (hs.veil _ _ _ _ hi)).1.trans_le ?_
  refine (Batch.Proof.eachBytes_le fun x hx => ?_).trans (Nat.mul_le_mul_left _ (by simpa using hs.sub.length_le))
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact input_ok (account_in (hs.lt hi)).1
theorem bytesOf_le {β : Type → Type} (f : ∀ {R : Type} [CommRing R], Check.Checks R → ℕ → β R → List R) (x : Prove.Six β) {n : ℕ}
    (h : Honest.Account.Both (fun C i p _ => (f C i p).length ≤ n) x x) : (SeedEngineFirm.bytesOf f x).length ≤ 6 * (1312 * n) := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h.imp (Q := fun C i p _ => (encode 2 C.whole (C.wrap (f C i p))).length ≤ 1312 * n) fun C i p _ _ k e => by
    have ok := input_ok k.mem.1
    rw [k.whole, (k.has _).encode_length ok]
    exact (Batch.Proof.ringBytes_le ok _).trans (Nat.mul_le_mul_left _ e)
  refine le_trans (le_of_eq ?_) (Nat.add_le_add a1 (Nat.add_le_add a2 (Nat.add_le_add a3 (Nat.add_le_add a4 (Nat.add_le_add a5 a6))))) |>.trans (by omega)
  simp only [← List.length_append]
  exact congrArg List.length (by rw [← List.append_nil (encode 2 Check.checkLarge.whole _)]; rfl)
theorem proved_le (W : Words64) {aes k kid case a own shadow message sm} (ha : IsSheet a own) (small : entries own.book < 2 ^ 30)
    (e : (proved aes k kid case own shadow).run = some (.ok (message, sm))) : message.length < 2 ^ 44 := by
  obtain ⟨s, a1, -, -, -, -, w, -, c, -, -, -, -, -, rfl, -⟩ := proved_ok e
  obtain ⟨r, -, hr⟩ := spec_imp_exists (SeedEngineFirm.Proof.Account.of_spec W SeedEngineFirm.Proof.books_holds ha.book.1 ha.book.2.1 small)
  rw [a1] at hr
  obtain ⟨v, -, hv⟩ := matches_ok' hr
  have deep := hv.deep
  generalize hμ : SeedEngineFirm.maskOf aes k own.j (statementOf kid case shadow) s.asks = μ
  have l0 : (μ 0).ss.length < 2 ^ 30 := by rw [← hμ, short_length]; exact hv.input 0
  have l1 := bytesOf_le (fun C i e => less C e (μ (1 + i))) (own.book.add shadow.book).inner (n := 2 ^ 30) (by
    simp only [entries, Prove.Book.sizes, List.flatten_cons, List.flatten_nil, List.sum_append, List.sum_cons, List.sum_nil] at small
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine (List.length_zipWith.trans_le (min_le_left ..)).trans ((List.length_map _).trans_le ?_) <;>
      dsimp only [Prove.Book.add, Prove.Rows.add] <;> omega)
  have l2 := List.sum_le_card_nsmul (((List.range (s.levels + 1)).map fun l => SeedEngineFirm.bytesOf (Honest.Account.sentAt s μ l) (c l)).map List.length) (6 * (1312 * 14))
    fun x hx => by
      simp only [List.map_map, List.mem_map] at hx
      obtain ⟨l, -, rfl⟩ := hx
      refine bytesOf_le _ _ (Honest.Account.Both.all _ _ fun C i p _ hi _ => ?_)
      unfold Honest.Account.sentAt less valuesAt lastOf
      split_ifs with _ q
      · have := hv.entry hi q
        simp only [Check.Parts.values, List.length_zipWith, List.length_map, List.length_range']
        omega
      all_goals simp
  have l3 (l : List Fs) : (encode 2 .Short (.ten l)).length = (l.length * 10 + 7) / 8 := by simp [encode, pack, Batch.Vec.ss]
  simp only [List.flatten_cons, inputBytes, List.length_append, List.length_flatten, l3, List.length_map, List.length_zipWith,
    List.length_range, smul_eq_mul] at l2 ⊢
  omega

end Refine.FrazilRobust.Proof.Sheets

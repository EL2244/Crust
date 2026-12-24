import Model.S2.Count
import Model.TP.Peek
namespace E2E.S2.Pk
open MM Classical Skel Skel.Dist Skel.Prog E2E.RO E2E.SK E2E.SK.F
variable {K : Kem1} {U : Setup} {cap : Caps} {E : Env} {s : RWorld K}

theorem np_hello {p hd name per seed} : NP0 (rhello U s p hd name per seed) := by
  unfold rhello
  refine NP0.bind (np_getEk _) fun _ => NP0.bind (np_getH rfl) fun _ => NP0.bind (np_getH rfl) fun _ => NP0.bind (np_getH rfl) fun _ =>
    NP0.bind (np_each (fun j => NP0.map ?_ _) _) fun _ => (np_getBig rfl).map _
  split
  · split
    · exact np_getCt rfl
    · exact budget_fail _ _
  · exact np_getCt rfl
theorem pk_le (q : BQ K) : isPk q ≤ q.isCall := by
  cases q with
  | ro c =>
    cases c with
    | pub c => exact Nat.zero_le _
    | key v c => cases c <;> first | exact Nat.le_refl _ | exact Nat.zero_le _
  | _ => exact Nat.zero_le _
theorem pk_step (np : Nat) (named : Bool) (q : RCmd K) : Budget isPk (rstep U cap E np named s q) q.isRo := by
  cases q with
  | hash x => exact (np_getY rfl).map _
  | ro x =>
    have b : Budget isPk (getBig (K := K) (.ro x)) 1 := ⟨pk_le (.ro x), fun a => by cases a <;> first | trivial | exact budget_fail _ _⟩
    exact pbud_map b _
  | ek p => exact (np_getEk _).map _
  | setEk p e => trivial
  | okRun p a => trivial
  | approve p a => exact np_ite trivial trivial
  | withdraw p a => trivial
  | task p hd name per seed =>
    refine np_ite trivial (np_ite (budget_fail _ _) (np_ite np_hello ?_))
    split
    · exact np_hello
    · trivial
  | drop n => simp only [rstep]; split <;> trivial
  | copy n =>
    simp only [rstep]; split
    · exact np_ite (budget_fail _ _) trivial
    · trivial
  | first n ns cts rc =>
    simp only [rstep]; split
    · exact np_ite trivial np_first
    · trivial
  | fin n =>
    simp only [rstep]; split
    · split
      · exact np_ite trivial ((np_hashes ..).bind fun _ => (np_wrap ..).map _)
      · trivial
    · trivial
  | handed n tags =>
    simp only [rstep]; split
    · exact np_ite trivial (np_ite trivial ((np_each (fun _ => np_getBit rfl) _).bind fun _ => trivial))
    · trivial
  | reply n x sum rc =>
    simp only [rstep]; split
    · split
      · exact np_run
      · split
        · exact np_keygen
        · exact np_batch
        · exact np_last
      · trivial
    · trivial
  | request n ms I M =>
    simp only [rstep]; split
    · split
      · exact np_begin
      · trivial
    · trivial
  | «unseal» n t tags => exact np_inPhase fun _ _ _ _ _ => np_unseal
  | phase n t x sum lk => exact np_inPhase fun _ _ _ _ _ => np_online
  | check n t j ys => exact np_inPhase fun _ _ _ _ _ => np_check
  | free n t g bit x => exact np_inPhase fun _ _ _ _ _ => np_free
  | hear p name x => exact np_hear.map _
end E2E.S2.Pk

namespace E2E.S2
open MM Fields Classical Skel Skel.Q Skel.Prog E2E.RO
variable {K : Kem1} {R : Reg' K} {α : Type}
attribute [local irreducible] rstep in
theorem pk_count (pr : RWorld K → Prop) (U : Setup) (cap : Caps) (c : Caps2) (named : Bool) (A : Adv2 R α)
    {fin : Env → α → RWorld K → BP K Bool} (hf : OnlyH fin) {qH q qR qM qA : Nat} (hA : Within2 A qH q qR qM qA) (E h) :
    (gameT pr U cap c named A fin E h).Budget isPk 0 qR := by
  have st : ∀ (s : RWorld K) x, Budget isPk (rctrl U cap E c.np named s x) (RCmd.isRo x) := fun s x => Pk.pk_step c.np named x
  have fn : ∀ r : α × RWorld K, Budget isPk (if pr r.2 then fin E r.1 r.2 else .ret false) 0 := fun r => by
    split
    · exact SK.F.budget_le (c := BQ.isCall) Pk.pk_le (hf E _ _)
    · trivial
  exact ((Count.fix_bud h (hA E).2.2.1).via (fun _ => []) st {}).bind (m := 0) fun r => .ofProg (fn r)

end E2E.S2

import MoulinHelped.Sealed.OnBytes.Keys.Witness.StoresRun
import MoulinHelped.Sealed.OnBytes.Keys.Witness.TestStatement
/-! # The tag test decides the store: proofs -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Keys.Making.Seen
open Classical Finset Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinHelped.Sessions (types Mac Memory Need Out Batch Phase hear send pairOf)
open MoulinHelped.ByteMove.Two (Tri Sit tb zeros commonOf privateOf listOf handOf sumOf Plain ownOf outOf)
open MoulinHelped.Fast.Witness (mk0D_ok)
open MoulinHelped.ByteMove.Two (trio_on0 trio_ok)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open MoulinHelped.Witness (servedLog)
variable {α β : Type}

/-- The list does not open the value 0. -/
def Bad (l : Sit → Vals) : Prop := ¬ ∃ y, fit Tri.point tK.testers (tK.degree true) l = some y ∧ wide (y 0) = 0
/-- After n more messages comes one whose reply ends the run on a bad list. -/
inductive Gate (fin : β → ℕ → Prop) : PostCommit Tri β → ℕ → Prop
  | done {b n} : fin b n → Gate fin (.done b) n
  | fail {n} : Gate fin .fail n
  | ask {x k n} : (∀ y, Gate fin (k y) n) → Gate fin (.ask x k) n
  | fly {m k n} : (∀ r l, Gate fin (k r l) n) → Gate fin (.send m k) (n + 1)
  | last {m k} : m.spread = false ∧ m.lists = true → (∀ r l, Bad l → k r l = .fail) → Gate fin (.send m k) 0
variable {fin : β → ℕ → Prop} {n : ℕ}
theorem gate_bind {p : PostCommit Tri α} {f : α → PostCommit Tri β} (h : Gate (fun a n => Gate fin (f a) n) p n) : Gate fin (p >>= f) n := by
  show Gate fin (p.bind f) n
  induction h with
  | done u => exact u
  | fail => exact .fail
  | ask _ ih => exact .ask ih
  | fly _ ih => exact .fly ih
  | last u v => exact .last u fun r l b => by rw [v r l b]; rfl
theorem gate_require {c : Prop} {f : Unit → PostCommit Tri β} (h : Gate fin (f ()) n) : Gate fin (require c >>= f) n := by
  unfold require; split_ifs
  exacts [h, .fail]
theorem gate_fitted {s d l} {f : (ℕ → Vals) → PostCommit Tri β} (h : ∀ v, Gate fin (f v) n) : Gate fin (fitted s d l >>= f) n := by
  unfold fitted; cases fit Tri.point s d l
  exacts [.fail, h _]
theorem gate_listing {i s e x step} {f : (Sit → Vals) → PostCommit Tri β} (h : ∀ l, Gate fin (f l) n) : Gate fin (listing i s e x step >>= f) (n + 1) := .fly fun _ l => h l
theorem gate_list {i s e x step s' d} {f : Vals → PostCommit Tri β} (h : ∀ v, Gate fin (f v) n) :
    Gate fin ((do pure ((← fitted s' d (← listing i s e x step)) 0)) >>= f) (n + 1) := gate_bind (gate_listing fun _ => gate_fitted fun _ => .done (h _))
theorem gate_spread {t i c x more} {f : Vals × Vals → PostCommit Tri β} (h : ∀ v, Gate fin (f v) n) : Gate fin (openBatched t i c x more >>= f) (n + 2) :=
  gate_bind (.fly fun _ _ => gate_fitted fun _ => gate_listing fun _ => gate_fitted fun _ => .done (h _))
theorem testers : tK.testers = univ := (if_pos rfl).trans trio_on0
theorem gate_keying (j : Sit) : Gate (fun _ _ => False) ((fun _ => (none : Option ReadyBatch)) <$> keygenFinish tK j 0 0 0) 7 := by
  refine gate_bind ?_
  unfold keygenFinish
  refine .fly fun r _ => ?_
  refine gate_bind (p := openChecked tK j (· .seedCoin)) (gate_listing fun _ => gate_fitted fun _ => .done ?_)
  refine .ask fun A => .ask fun w => gate_spread fun v => gate_require (gate_require (gate_bind ?_))
  unfold tagTest
  dsimp only
  refine gate_list fun _ => gate_list fun _ => gate_list fun _ => .last ⟨rfl, decide_eq_true (testers ▸ mem_univ j)⟩ fun r l b => ?_
  show ((fitted tK.testers (tK.degree true) l >>= fun y => pure (y 0) : PostCommit Tri Vals) >>= fun z => require (wide z = 0)) = .fail
  unfold fitted
  rcases e : fit Tri.point tK.testers (tK.degree true) l with _ | y
  · rfl
  · exact if_neg fun u => b ⟨y, e, u⟩
theorem Gate.served (g : Oracles) {p : PostCommit Tri β} (h : Gate fin p n) : Gate fin (servedLog g p).2 n := by
  induction h with
  | ask u ih => rename_i x _ _; cases x <;> first | exact ih _ | exact .ask u
  | done u => exact .done u
  | fail => exact .fail
  | fly u => exact .fly u
  | last u v => exact .last u v
variable {S : Plot} {j : Sit} {a : (x : Wish Tri) → x.Ans} {γ : (z : OnBytes.Oracle Tri) → OnBytes.Oracle.Ans Tri z} {T' : Table Tri}
theorem fits (S : Plot) (n) : S.Fits n (ByteMove.Two.heard tK (F n) (S.B n) (fun _ => []) [] none) := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem gate_at (ok : S.Ok) (j) : ∀ n ≤ 7, Gate (fun _ _ => False) (S.q n j) (7 - n)
  | 0, _ => by have := (gate_keying j).served S.g; rwa [ok.enter j] at this
  | n + 1, u => by
    have h := gate_at ok j n (by omega)
    obtain ⟨m, k, e, -⟩ := ok.flies n (by omega) j
    rw [e, show 7 - n = 7 - (n + 1) + 1 by omega] at h
    cases h with
    | fly v => exact (congrArg (fun y => Gate _ y.2 _) ((ok.late n (by omega) j m k e).2 _ (fits S _))).mp ((v _ _).served S.g)
theorem gate_last (ok : S.Ok) (j) {s k} (e : S.q 7 j = .send s k) : (s.spread = false ∧ s.lists = true) ∧ ∀ r l, Bad l → k r l = .fail := by
  have h := gate_at ok j 7 le_rfl
  rw [e] at h
  cases h with | last u v => exact ⟨u, v⟩
theorem good_list (ok : S.Ok) : ¬ Bad (listOf tK (F 30) (S.B 30)) := fun b => by
  obtain ⟨s, k, e, -⟩ := ok.flies 7 (by omega) s0
  obtain ⟨s', k', e', -⟩ := ok.flies 8 le_rfl s0
  have := (ok.late 7 (by omega) s0 s k e).2 _ (fits S _)
  rw [(gate_last ok s0 e).1.1, if_neg Bool.false_ne_true, (gate_last ok s0 e).2 _ _ b, e'] at this
  cases (Prod.mk.inj this).2
/-- A reply on a bad list stores nothing. -/
theorem replied_bad (ok : S.Ok) {m : Memory Tri} (h : Holds S 30 j m) (g : (x : Need Tri) → x.Ans) {r : Broadcast Tri} (b : Bad r.list) (v w handed tags) :
    (eval g (replied j tK m v 0 w r handed tags)).2.2 = none := by
  obtain ⟨p, s, k, -, ph, fl, e, -⟩ := (if_neg (by decide)).mp h
  obtain ⟨⟨sp, -⟩, no⟩ := gate_last ok j e
  simp only [replied, ph]
  rw [eval_bind]
  have : ∀ q, eval g (hear tK true p r handed tags) = some (.inr q) → q = .fail := fun q u => by
    unfold hear at u; rw [fl.wait, fl.head] at u; dsimp only at u
    rw [eval_bind, eval_pure, sp, if_neg Bool.false_ne_true, no r _ b] at u
    split_ifs at u
    · cases u
    · have all (z : Option Sit) : z.elim (Sum.inr PartySteps.fail) (fun i => Sum.inl (Response.complaint i)) = (.inr q : Response Tri ⊕ PostCommit Tri (Option ReadyBatch)) → q = .fail := by
        cases z <;> intro v <;> cases v; rfl
      exact all _ (Option.some.inj u)
  generalize eval g (hear tK true p r handed tags) = z at this
  rcases z with _ | _ | q
  · rfl
  · rfl
  · obtain rfl := this q rfl
    dsimp only
    rw [if_neg fun u : Departs j tK => nomatch u.1]
    rfl
def listing' (u : Sit → Vals) (j : Sit) : Message Tri := { entry := fun _ => u j }
theorem round_test : F 30 = [.echo "tag test" tK.partyList tK.partyList [(false, 8), (true, 16)] []] := rfl
theorem list_test (b : Sit → Message Tri) (j) : listOf tK (F 30) b j = cut (8, 16) ((b j).entry j) := by
  have o := kind.olds j
  simp [round_test, listOf, ByteMove.Two.listed, Field.senders, Field.entry, o, Form.span, span]
theorem reply_test (b : Sit → Message Tri) (i) : replyTo b 30 i = tested fun j => (b j).entry j := by
  have c : commonOf tK (F 30) b (fun _ => zeros 64) = (List.finRange Tri.n).flatMap fun j => MoulinHelped.pack [(false, 8), (true, 16)] ((b j).entry j) := by
    simp only [round_test, commonOf, List.flatMap_cons, List.flatMap_nil, List.append_nil, Field.senders, Field.entry, ite_self, olds]; rfl
  have p : privateOf tK (F 30) b (fun _ _ => zeros 1568) i = zeros 64 := by
    simp only [round_test, privateOf, List.flatMap_cons, List.flatMap_nil, List.append_nil, olds]
    rcases sit i with rfl | rfl | rfl <;> rfl
  rw [replyTo, c, p]; rfl
theorem tested_cut (u : Sit → Vals) : tested (fun j => cut (8, 16) (u j)) = tested u := by
  have (x : Vals) : MoulinHelped.pack [(false, 8), (true, 16)] (cut (8, 16) x) = MoulinHelped.pack [(false, 8), (true, 16)] x := Byte.pack_cut _ x
  simp only [tested, this]
theorem takes_bad (ok : S.Ok) {x : Seat Tri} (h : Sits S 30 j x) {u : Sit → Vals} (own : u j = (S.B 30 j).entry j) (b : Bad fun i => cut (8, 16) (u i)) (ar) :
    ∀ z ∈ eval a (x.take j W ar (eval a (x.reads j W (.reply (tested u))))), z.2.2 = none := by
  obtain ⟨len, hd⟩ := h.later (by decide)
  obtain ⟨bt, wt, le, -⟩ := hd.shows
  have dp : x.proc.depth = 30 := by simp only [Proc.depth, bt, if_true, len]
  obtain ⟨r, list, ow, rd, fit, -⟩ := formPart.later x j (listing' u) 30 h.task dp (by decide) (by decide) (le.trans own.symm)
  rw [reply_test] at rd
  have bl : Bad r.list := by rw [fit.2.1, funext (list_test _)]; exact b
  erw [rd]
  rw [eval_pure]
  unfold Seat.take; dsimp only
  rw [if_neg (by rw [h.task]; exact Bool.false_ne_true), if_pos ⟨h.live, wt _ rfl⟩, Seat.reply, eval_bind]
  dsimp only
  have drop : ∀ z ∈ eval a x.drop, z.2.2 = none := fun z u => by cases u; rfl
  have two {c : Prop} {d : Decidable c} {p q : Acts Tri (Result Tri)} (u : ∀ z ∈ eval a p, z.2.2 = none) (v : ∀ z ∈ eval a q, z.2.2 = none) :
      ∀ z ∈ eval a (@ite _ c d p q), z.2.2 = none := by split_ifs <;> assumption
  have one {α} {p : Acts Tri α} {f : α → Acts Tri (Result Tri)} (u : ∀ z ∈ eval a (f (eval a p)), z.2.2 = none) : ∀ z ∈ eval a (p >>= f), z.2.2 = none := by rw [eval_bind]; exact u
  refine two drop ?_
  refine two ?_ ?_
  all_goals refine one ?_
  all_goals refine two drop ?_
  all_goals refine one ?_
  all_goals refine two ?_ ?_
  all_goals refine one ?_
  all_goals
    refine one ?_
    rw [eval_via, h.task, h.rid]
    have e := fun w => replied_bad ok hd (fun z => eval a (x.needs j W x.proc.th z)) bl x.share w (handOf tK (F 30) (listing' u) j) 0
    generalize hy : eval _ (replied ..) = y
    obtain ⟨⟨o, _⟩, _, _⟩ := y
    obtain rfl := (congrArg (·.2.2) hy).symm.trans (e _)
    cases o <;> first | exact drop | exact one (one fun z u => by cases u; rfl)
theorem step_bad (ok : S.Ok) {d : Desk Tri} (h : Desked S 31 j d) {u : Sit → Vals} (own : u j = (S.B 30 j).entry j) (b : Bad fun i => cut (8, 16) (u i)) :
    (eval a (d.step j W (.inr (.feed 0 (.reply (tested u)))))).2.named = [] := by
  obtain ⟨-, -, -, mk, nm⟩ := h
  obtain ⟨x, hx, sit, -⟩ := mk 30 rfl
  have e := takes_bad (a := a) ok sit own b d.armed
  simp only [Desk.step, Desk.give, Option.mem_def.1 hx, Option.elim, eval_bind, eval_pure, Option.any_some, stays sit.task, Bool.false_eq_true, if_false]
  generalize eval a (x.take ..) = z at e
  rcases z with _ | ⟨w, c, y⟩
  · exact nm
  · obtain rfl : y = none := e _ rfl
    exact (List.append_nil _).trans nm
theorem bad_of {u : Sit → Vals} (h : Off u) : Bad fun i => cut (8, 16) (u i) := fun ⟨y, e, z⟩ => by
  obtain ⟨c, hc, ne⟩ := h
  rw [testers] at e
  exact ne (fit_unique (fun a _ b _ e => Fin.ext (Nat.succ_injective e)) (fun a _ => (trio_ok.1 a).2) (by decide) e (fun j _ => hc j) 0 (Nat.zero_le _) ▸ z)
theorem off_some (ok : S.Ok) (i : Sit) : ∃ u : Sit → Vals, u i = listOf tK (F 30) (S.B 30) i ∧ Off u := by
  obtain ⟨y, e, z⟩ := not_not.1 (good_list ok)
  rw [testers] at e
  have line (j : Sit) : listOf tK (F 30) (S.B 30) j = curve 1 y (Tri.point j) := fit_spec e j (mem_univ j)
  let δ : Vals := Pi.single 0 (1, 0)
  refine ⟨fun j => listOf tK (F 30) (S.B 30) j + ((Tri.point j : Twin) - Tri.point i) • δ, by simp, fun k => if k = 0 then y 0 - (Tri.point i : Twin) • δ else y 1 + δ, fun j => ?_, fun w => ?_⟩
  · have c : cut (8, 16) (listOf tK (F 30) (S.B 30) j + ((Tri.point j : Twin) - Tri.point i) • δ) = listOf tK (F 30) (S.B 30) j + ((Tri.point j : Twin) - Tri.point i) • δ := by
      rw [list_test]
      funext k
      by_cases u : k = 0
      · subst u; simp [cut]; rfl
      · simp [cut, δ, u]; omega
    rw [c, line]
    simp only [curve, sum_range_succ, range_zero, sum_empty, pow_zero, one_smul, zero_add, pow_one, if_true, one_ne_zero, if_false, smul_add, sub_smul]
    abel
  · have a := congrFun ((LinearEquiv.map_eq_zero_iff _).1 (congrArg Prod.fst w)) 0
    have a' := congrFun ((LinearEquiv.map_eq_zero_iff _).1 (congrArg Prod.fst z)) 0
    have p : ((Tri.point i : ℕ) : Moulin.Fp) = 0 := by simpa [δ, show (y 0 0).1 = 0 from a'] using a
    rw [ZMod.natCast_eq_zero_iff] at p
    have := Nat.le_of_dvd (trio_ok.1 i).1 p
    have := (trio_ok.1 i).2
    have : 128 < Moulin.P := by decide
    omega
theorem needsTest : NeedsTest := by
  obtain ⟨S, ok⟩ := plot
  obtain ⟨f, e, tb⟩ := tablePart S.g S.T S.T S.key
  obtain ⟨l, -, h⟩ := stands_at ok (o := tableAt S.g f e) (fun m => let ⟨γ, a, v, q, _, st⟩ := tb m; ⟨γ, a, v, q, st⟩) 31 (by decide)
  refine ⟨Tri, site, kem, S.g, f, e, l, listOf tK (F 30) (S.B 30), start, trio_ok, rfl, rfl, rfl, fun m i => ?_⟩
  obtain ⟨γ, a, v, q, -, st⟩ := tb m
  have dk := (h m).desk i; rw [lvl_out (notMem_empty i)] at dk
  have ends (u : Sit → Vals) : ((after (tableAt S.g f e m) (l ++ [(i, .feed 0 (.reply (tested u)))]) start).state i).1.2 =
      (eval (a i) (((after (tableAt S.g f e m) l start).state i).1.2.step i W (.inr (.feed 0 (.reply (tested u)))))).2 := by
    obtain ⟨x, e', -⟩ := st _ i (.inr (.feed 0 (.reply (tested u)))) (h m).clear (.inr (.inl ⟨_, _, rfl⟩))
    rw [after_snoc]; dsimp only; rw [e']; dsimp only; rw [update_self]; rfl
  have mine : listOf tK (F 30) (S.B 30) i = (S.B 30 i).entry i := by
    obtain ⟨s, k, e', -⟩ := ok.flies 7 (by omega) i
    have := (ok.late 7 (by omega) i s k e').1 (gate_last ok i e').1.2
    rwa [(gate_last ok i e').1.1] at this
  refine ⟨?_, ⟨_, Run.eval_mem _ _, ?_⟩, fun u own off => ⟨_, Run.eval_mem _ _, (congrArg Desk.named (ends u)).trans (step_bad ok dk (own.trans mine) (bad_of off))⟩, off_some ok i⟩
  · refine (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, ?_⟩
    refine (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, ?_⟩
    exact (PMF.mem_support_bind_iff ..).2 ⟨seed, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff ..).2 rfl⟩
  · obtain ⟨r, nm⟩ := (if_neg (by decide)).mp (steps ok formPart v (q i) (by decide) dk).1.2.2.2.2
    have t : tested (listOf tK (F 30) (S.B 30)) = replyTo (S.B 30) 30 i := by rw [reply_test, funext (list_test _), tested_cut]
    refine ne_of_eq_of_ne (congrArg Desk.named (ends _)) ?_
    rw [t]; erw [nm]; nofun
end MoulinHelped.Sealed.OnBytes.Keys.Making.Seen

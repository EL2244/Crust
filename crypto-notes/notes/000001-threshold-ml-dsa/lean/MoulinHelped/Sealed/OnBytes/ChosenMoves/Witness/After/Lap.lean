import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.After.Moved
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.After.Statement
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.After.SixTight
import MoulinHelped.Sealed.OnBytes.Keys.Witness.SignsLap
/-! # The batch and the phase at the new committee -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Seen.After
open Classical Finset Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinHelped.Sessions (types Mac Memory Need Out Batch Phase hear send)
open MoulinHelped.ByteMove.Hand (Tri Sit tK tH Kind zeros commonOf privateOf listOf handOf sumOf Plain keyTask handTask)
open MoulinHelped.Linking (passAt)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open MoulinHelped.ByteMove.Hand (Sc lvl all_rounds lvl_self lvl_out lvl_other lvl_next)

open MoulinHelped.ByteMove.Six (S1 tb)
open MoulinHelped.Sealed.OnBytes.RunSix (two partsB Valued ProcPart Small)
open MoulinHelped.Sessions (holding share)
open MoulinHelped.Sealed.OnBytes.RunSix (fed)
open MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Signing (Spoke telling)

def lower : Setting Tri Unit := ⟨.ret ((), fun _ => false), (formOf W).level, 0, [], fun _ => []⟩
def asked (key : KeyInfo) : Request (types Tri Unit) := ⟨holding Tri Unit (formOf W).level [key] key, (tb key).signers, [], .attempts [0]⟩
def ageAt (n : ℕ) : ℕ := if n ≤ 20 then n - 1 else n - 2
/-- The steps of one process, as ProcPart gives them. -/
structure Path (key : KeyInfo) (d : Vals) (T : Table Tri) (feed : ℕ → Sit → Feed) (St : ℕ → Sit → Proc Tri → Prop) (w₁ w₄ : Sit → Bytes) : Prop where
  (home : key.committee = 1) (plain : MoulinHelped.ByteMove.Six.Plain T) (start : ∀ j, St 0 j (RunSix.first key)) (whole : ∀ n j, RunSix.Whole (feed n j))
  step : ∀ (N : Setting Tri Unit) l ar γ n a, ∀ j ∈ S1, Valued γ Chain.table j T → n < 23 → Admits j l (tb key) → share l (tb key) j = some d →
      (n = 19 → ⟨holding Tri Unit N.level (l.map (·.2.1)) key, (tb key).signers, [], .attempts [0]⟩ ∈ ar) → St n j a →
      a.t = tb key ∧ (∀ w, a.falls j N.form (eval (RunSix.asks γ j) (a.reads j N.form l (feed n j))) w = false) ∧
      ∃ y b, fed N γ j l ar a (feed n j) = some (y, b) ∧ b.t = tb key ∧ b.rid = two ∧ b.depth ≠ 0 ∧ a.age = n ∧ St (n + 1) j { b with age := a.age + 1 } ∧
        let w := printed j N.form (faceOf b.memory (feed n j).slot) y
        (n = 19 → w = .octets (w₁ j)) ∧ (n = 22 → w = .octets (w₄ j))
variable {key : KeyInfo} {d : Vals} {T T₀ : Table Tri} {feed : ℕ → Sit → Feed} {St : ℕ → Sit → Proc Tri → Prop} {w₁ w₄ : Sit → Bytes} {j : Sit} {n : ℕ} {m : Mac}
variable (key feed) in
/-- The move for party j at level n, and its order: the batch, the approval, and the phase. -/
def moveAt (n : ℕ) (j : Sit) : Command (types Tri Unit) ⊕ Bid := if n = 0 then .inr batching else if n = 20 then .inl (.sign (asked key)) else .inr (.feed 2 (feed (ageAt n) j))
variable (key feed) in
def orderAt (n : ℕ) (j : Sit) : Command (types Tri Unit) ⊕ Order Tri := if n = 0 then .inr (.start 2 (tb key) (2 ^ 64 * 2, 0) partsB (roster 1, roster 1)) else
  if n = 20 then .inl (.sign (asked key)) else .inr (.feed 2 (feed (ageAt n) j))
variable (key) in
def markAt (n : ℕ) : Option (Task Tri × Dig × ℕ) := if n = 0 ∨ n = 20 then none else some (tb key, two, ageAt n)
variable (key d St) in
/-- The desk of party j at level n. -/
structure Placed (n : ℕ) (j : Sit) (e : Desk Tri) : Prop where
  (armed : e.armed = if n ≤ 20 then [] else [asked key]) (free : n = 0 → e.procs 2 = none) (named : ∃ ring, e.named = [(zeros 64, key, d, ring)])
  batch : 1 ≤ n → ∃ x ∈ e.procs 2, (x.share = d ∧ x.ring.new = ∅) ∧ St (ageAt n) j x.proc
theorem put_two {β : Type} {k : DecidableEq ℕ} (f : ℕ → Option β) (v : β) : v ∈ @update _ _ k f 2 (some v) 2 := @update_self _ _ k 2 (some v) f
theorem on_batch (x : Seat Tri) (h : x.proc.t = tb key) :
    (∀ y, x.reads j W y = (.layer <| filed W x.proc y ·) <$> old x.ring (x.proc.reads j lower.form [(j, key, x.share)] y)) ∧ ∀ ar z, x.take j W ar (.layer z) =
      Option.map (fun y => (y.1, { x with proc := y.2 }, none)) <$> old x.ring (x.proc.take j lower.form [(j, key, x.share)] ar z) := by
  obtain ⟨⟨t, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _⟩ := x
  dsimp only at h; subst h
  exact ⟨fun _ => rfl, fun _ _ => rfl⟩
theorem filed_whole {y : Feed} (h : RunSix.Whole y) (p : Proc Tri) (x) : filed W p y x = x := by
  cases y with
  | sign k z => obtain ⟨_, _, _, _, e⟩ := h k z rfl; simp only [filed, e]
  | _ => rfl
theorem signers_eq (key : KeyInfo) : (tb key).signers = S1 := by
  show S1.filter (fun j => Tri.point j ∈ ({1, 2, 3} : Finset ℕ)) = S1
  decide
theorem batch_ok (home : key.committee = 1) : (tb key).Ok := MoulinHelped.ByteMove.Six.Script.Kind.ok ⟨key, home, rfl⟩
theorem eval_olds {α : Type} {κ : Ring Tri} (e : κ.new = ∅) (p : OnBytes.Steps Tri α) :
    eval (asks Chain.table T₀ T m j) (old κ p) = eval (RunSix.asks (inner Chain.table T₀ T m j ⟨fun _ => none, ∅⟩) j) p :=
  (eval_via ..).trans (congrArg (eval · p) (funext fun x => congrArg (eval · (x.real j 0 0)) (inner_eq e)))
theorem moves (ok : Path key d T feed St w₁ w₄) (pl : Plain tK T₀) (hj : j ∈ S1) (hn : n < 25) {e : Desk Tri} (h : Placed key d St n j e) :
    let y := eval (asks Chain.table T₀ T m j) (e.step j W (orderAt key feed n j))
    Placed key d St (n + 1) j y.2 ∧ (y.1.mark = markAt key n ∧ y.1.trusts = none) ∧ (n = 21 → y.1.word = .octets (w₁ j)) ∧ (n = 24 → y.1.word = .octets (w₄ j)) := by
  obtain ⟨ar, h₁, ⟨ring, nm⟩, bt⟩ := h
  have home := ok.home
  have tok := batch_ok home
  have q : Quiet Chain.table T₀ j (asks Chain.table T₀ T m j) := quiet pl
  have V := valued (g := Chain.table) (T := T₀) (m := m) hj ok.plain
  generalize ha : asks Chain.table T₀ T m j = a at q ⊢
  have olds {α : Type} {κ : Ring Tri} (e : κ.new = ∅) (p : OnBytes.Steps Tri α) : eval a (old κ p) = _ := ha ▸ eval_olds e p
  generalize inner Chain.table T₀ T m j ⟨fun _ => none, ∅⟩ = γ at V olds
  unfold orderAt markAt
  by_cases c₂ : n = 0
  · subst c₂
    have hold : e.holds j W (tb key) partsB = some (d, ⟨ring, ∅⟩) := by
      rw [Desk.holds, show W.shape partsB (tb key).committee (target (tb key)) = shape partsB key.committee key.committee from rfl, home, shape_batch]
      simp [bare, keyIn, home, nm, Task.parties, Task.receivers, hj]
    have ad : eval a (admits (tb key) (roster 1, roster 1) partsB) = true := by
      unfold admits
      rw [eval_bind, eval_bind, eval_pure, show ∀ y ρ, eval a (wish (.cohort y ρ)) = a (.cohort y ρ) from fun _ _ => rfl, show (tb key).committee = 1 from home, q.cohort 1 le_rfl]
      exact decide_eq_true ⟨by decide +kernel, (if_neg Bool.false_ne_true).mpr (by decide)⟩
    simp only [if_true, Desk.step, hold]
    rw [if_pos ⟨h₁ rfl, tok, mem_union_left _ hj⟩, eval_bind, ad, if_neg (by simp), eval_bind,
      show eval a (wish (.old _ (.nonce _))) = a (.old _ (.nonce _)) from rfl, q.nonce, show placed (tb key) (mates j (tb key)) = [] by simp [placed, mates], eval_bind]
    refine ⟨⟨ar, nofun, ⟨ring, nm⟩, fun _ => ⟨_, put_two e.procs _, ?_⟩⟩, ⟨by simp, if_pos hj⟩, nofun, nofun⟩
    exact ⟨⟨rfl, rfl⟩, ok.start j⟩
  rw [if_neg c₂]
  obtain ⟨x, hx, sh, st⟩ := bt (by omega)
  by_cases c₃ : n = 20
  · subst c₃
    exact ⟨⟨congrArg (asked key :: ·) ar, nofun, ⟨ring, nm⟩, fun _ => ⟨x, hx, sh, st⟩⟩, ⟨rfl, rfl⟩, nofun, nofun⟩
  have ag : ageAt (n + 1) = ageAt n + 1 := by unfold ageAt; split_ifs <;> omega
  have shr : share [(j, key, d)] (tb key) j = some d := by simp [share, State.share, Task.parties, hj]
  obtain ⟨ht, nf, y, b, e', bt, br, dp, age, st', w₂, w₃⟩ := ok.step lower [(j, key, d)] e.armed γ (ageAt n) x.proc j hj V (by unfold ageAt; split_ifs <;> omega) ⟨tok, rfl, hj, by rw [shr]; rfl⟩ shr
    (fun u => by rw [ar, if_neg (by unfold ageAt at u; split_ifs at u <;> omega)]; exact .head _) st
  have rd : eval a (x.reads j W (feed (ageAt n) j)) = .layer (eval (RunSix.asks γ j) (x.proc.reads j lower.form [(j, key, d)] (feed (ageAt n) j))) := by
    rw [(on_batch x ht).1, eval_map, filed_whole (ok.whole _ _), olds sh.2, sh.1]
  have tk : eval a (x.take j W e.armed (.layer (eval (RunSix.asks γ j) (x.proc.reads j lower.form [(j, key, d)] (feed (ageAt n) j))))) =
      (fed lower γ j [(j, key, d)] e.armed x.proc (feed (ageAt n) j)).map fun y => (y.1, { x with proc := y.2 }, none) := by
    rw [(on_batch x ht).2, eval_map, olds sh.2, sh.1]; rfl
  have fl (w) : x.falls j W (.layer (eval (RunSix.asks γ j) (x.proc.reads j lower.form [(j, key, d)] (feed (ageAt n) j)))) w = false := nf w
  have ar' : e.armed = if n + 1 ≤ 20 then [] else [asked key] := by rw [ar]; split_ifs <;> first | rfl | omega
  simp only [if_neg c₃, Desk.step, Desk.give, Option.mem_def.1 hx, Option.elim, eval_bind, rd, tk, eval_pure, Option.any_some, fl, Bool.false_eq_true, if_false]
  have by' (d : Desk Tri) (c : Seat Tri) (u : d.procs 2 = some c) (w : c.proc.t = tb key) (z) : d.byPlace j 2 z = z := by
    cases z <;> first | rfl | (rw [Desk.byPlace, u]; exact if_neg (by rw [w]; exact Bool.false_ne_true))
  simp only [e', Option.map_some, eval_pure, if_neg dp, Option.map_none, Option.toList_none, List.append_nil, Desk.face, update_self, Option.elim]
  rw [by' _ _ (put_two e.procs _) bt]
  refine ⟨⟨ar', nofun, ⟨ring, nm⟩, fun _ => ⟨_, put_two e.procs _, sh, ag ▸ age ▸ st'⟩⟩, ⟨?_, trivial⟩, fun u => w₂ (by rw [u]; rfl), fun u => w₃ (by rw [u]; rfl)⟩
  rw [if_neg fun z => z.elim c₂ c₃, bt, br, age]

/-- The state after the moves l. -/
def told (o : Answers) (l : List (Sit × (Command (types Tri Unit) ⊕ Bid))) (c : Board) : Board := (eval o ((telling kem l).serve rule.answer c)).2
theorem told_cons (o x l) (c : Board) : told o (x :: l) c = told o l (eval o (rule.answer (.step x.1 0 x.2) c)).2 :=
  congrArg Prod.snd (eval_bind o (rule.answer (.step x.1 0 x.2) c) fun r => (telling kem l).serve rule.answer r.2)
theorem told_snoc (o l x) (c : Board) : told o (l ++ [x]) c = (eval o (rule.answer (.step x.1 0 x.2) (told o l c))).2 := by
  induction l generalizing c with
  | nil => exact told_cons ..
  | cons y l ih => rw [List.cons_append, told_cons, ih, told_cons]
theorem told_bids (o) (l : List (Sit × Bid)) (c : Board) : told o (l.map fun x => (x.1, .inr x.2)) c = after o l c := by
  induction l generalizing c with
  | nil => rfl
  | cons x l ih => rw [List.map_cons, told_cons, ih, after_cons]
theorem seen_step (c : Board) (i x y st sh) : seen ⟨c.log.add (.step i 0 x y []), st, sh⟩ = (seen c).add (.step i 0 (x.map id fun _ => .copy 0 0) y []) := rfl
variable (d St w₁ w₄) in
/-- Each new party stands at its level. -/
structure Runs (k₀ : KeyInfo) (n : ℕ) (D : Finset Sit) (c : Board) : Prop where
  (clear : Clear c) (desk : ∀ j ∈ S1, Placed (moved k₀) d St (lvl n D j) j (c.state j).1.1.2)
  marks : ∀ i run x y l, .step i run x y l ∈ (seen c).events → (x = .inr (.copy 0 0) ∨ x = .inl (.sign (asked (moved k₀))) ∧ 20 < lvl n D i) ∧
    ∀ z ∈ y.mark, z.1 = tK ∧ z.2.1 = 0 ∨ z.1 = tH k₀ ∧ z.2.1 = one ∨ z.1 = tb (moved k₀) ∧ z.2.1 = two
  line : ∀ j, (∀ r, (ages (seen c) j r).Nodup) ∧ ∀ k ∈ ages (seen c) j two, k < ageAt (lvl n D j)
  (trusted : Trusted (seen c)) (old : Stored (seen c) k₀) (new : Stored (seen c) (moved k₀)) (ran : Ran (seen c) (tH k₀) one)
  took : ∀ i, ∀ k < 5, ∃ run x y n, .step i run x y n ∈ (seen c).events ∧ y.mark = some (tH k₀, one, k)
  approved : ∀ j ∈ S1, 20 < lvl n D j → (seen c).Started j 0 (.sign (asked (moved k₀)))
  first : ∀ j ∈ S1, 21 < lvl n D j → Spoke (seen c) j (tb (moved k₀)) two 19 (w₁ j)
  fourth : ∀ j ∈ S1, 24 < lvl n D j → Spoke (seen c) j (tb (moved k₀)) two 22 (w₄ j)
variable {k₀ : KeyInfo}
theorem lvl_up (D : Finset Sit) (j i : Sit) : lvl n D i ≤ lvl n (insert j D) i := by unfold lvl; simp only [mem_insert]; split_ifs <;> first | omega | tauto
theorem age_mono {a b : ℕ} (h : a ≤ b) : ageAt a ≤ ageAt b := by unfold ageAt; split_ifs <;> omega
theorem Runs.step {n D c j} (h : Runs d St w₁ w₄ k₀ n D c) (hj : j ∉ D) {y : Said Tri} {e u u'}
    (cl : Clear ⟨c.log.add (.step j 0 (moveAt (moved k₀) feed n j) y []), update c.state j ((((0, 0), e), u), u'), c.shared⟩)
    (d₁ : Placed (moved k₀) d St (n + 1) j e) (d₂ : y.mark = markAt (moved k₀) n) (d₀ : y.trusts = none) (d₄ : n = 21 → y.word = .octets (w₁ j)) (d₅ : n = 24 → y.word = .octets (w₄ j)) :
    Runs d St w₁ w₄ k₀ n (insert j D) ⟨c.log.add (.step j 0 (moveAt (moved k₀) feed n j) y []), update c.state j ((((0, 0), e), u), u'), c.shared⟩ := by
  have both (k : ℕ) (i) (v : k < lvl n (insert j D) i) : k < lvl n D i ∨ i = j ∧ n = k := by
    by_cases w : i = j
    · subst w; rw [lvl_self] at v; rw [lvl_out hj]
      exact (Nat.lt_succ_iff_lt_or_eq.1 v).imp_right fun e => ⟨rfl, e.symm⟩
    · exact .inl (lvl_other w ▸ v)
  have ag (i r) := ages_add (seen c) j ((moveAt (moved k₀) feed n j).map id fun _ => .copy 0 0) y i r (t := tb (moved k₀)) (rid := two) (k := if n = 0 ∨ n = 20 then none else some (ageAt n))
    (by rw [d₂, markAt]; split_ifs <;> rfl)
  refine ⟨cl, fun i hi => ?_, fun i run x z l v => ?_, fun i => ?_, trusted_add h.trusted _ _ (by rw [d₀]; nofun), ?_, ?_, ?_,
    fun i k u => let ⟨run, x, y, l, t, t'⟩ := h.took i k u; ⟨run, x, y, l, .tail _ t, t'⟩, fun i hi v => (both 20 i v).elim (fun v => ?_) fun w => ?_,
    fun i m v => (both 21 i v).elim (fun v => ?_) fun w => ?_, fun i m v => (both 24 i v).elim (fun v => ?_) fun w => ?_⟩
  · by_cases v : i = j
    · subst v; dsimp only; rw [lvl_self, update_self]; exact d₁
    · dsimp only; rw [lvl_other v, update_of_ne v]; exact h.desk i hi
  · rcases List.mem_cons.1 v with v | v
    · cases v
      refine ⟨?_, fun z w => ?_⟩
      · rw [lvl_self]; unfold moveAt; split_ifs
        exacts [.inl rfl, .inr ⟨rfl, by omega⟩, .inl rfl]
      · rw [d₂, markAt] at w; split_ifs at w <;> cases w
        exact .inr (.inr ⟨rfl, rfl⟩)
    · exact ⟨(h.marks _ _ _ _ _ v).1.imp_right fun w => ⟨w.1, w.2.trans_le (lvl_up D j i)⟩, (h.marks _ _ _ _ _ v).2⟩
  · rw [seen_step]
    obtain ⟨l₁, l₄⟩ := h.line i
    refine ⟨fun r => ?_, ?_⟩
    · rw [ag]; split_ifs with v w
      · exact l₁ r
      · obtain ⟨rfl, rfl⟩ := v
        rw [lvl_out hj] at l₄
        exact List.nodup_cons.2 ⟨fun x => (l₄ _ x).false, l₁ _⟩
      · exact l₁ r
    · rw [ag]
      by_cases v : j = i
      · subst v
        rw [if_pos ⟨rfl, rfl⟩, lvl_self]; rw [lvl_out hj] at l₄
        split_ifs with w
        · exact fun k x => (l₄ k x).trans_le (age_mono (by omega))
        · have : ageAt (n + 1) = ageAt n + 1 := by unfold ageAt; split_ifs <;> omega
          exact fun k x => (List.mem_cons.1 x).elim (fun _ => by omega) fun x => by have := l₄ k x; omega
      · rw [if_neg fun e => v e.1, lvl_other (Ne.symm v)]; exact l₄
  · obtain ⟨k, run, x, y, l, t, t'⟩ := h.old; exact ⟨k, run, x, y, l, .tail _ t, t'⟩
  · obtain ⟨k, run, x, y, l, t, t'⟩ := h.new; exact ⟨k, run, x, y, l, .tail _ t, t'⟩
  · obtain ⟨k, run, x, y, a, l, t, t'⟩ := h.ran; exact ⟨k, run, x, y, a, l, .tail _ t, t'⟩
  · obtain ⟨o, l, t⟩ := h.approved i hi v; exact ⟨o, l, .tail _ t⟩
  · obtain ⟨rfl, rfl⟩ := w
    exact ⟨y, [], .head _⟩
  · obtain ⟨run, x, y, l, t, t'⟩ := h.first i m v; exact ⟨run, x, y, l, .tail _ t, t'⟩
  · obtain ⟨rfl, rfl⟩ := w
    exact ⟨0, _, y, [], .head _, d₂.trans (if_neg (by omega)), d₄ rfl⟩
  · obtain ⟨run, x, y, l, t, t'⟩ := h.fourth i m v; exact ⟨run, x, y, l, .tail _ t, t'⟩
  · obtain ⟨rfl, rfl⟩ := w
    exact ⟨0, _, y, [], .head _, d₂.trans (if_neg (by omega)), d₅ rfl⟩
theorem Runs.skip {n D c j} (h : Runs d St w₁ w₄ k₀ n D c) (hj : j ∉ S1) : Runs d St w₁ w₄ k₀ n (insert j D) c := by
  have e (i) (u : i ∈ S1) : lvl n (insert j D) i = lvl n D i := lvl_other fun w => hj (w ▸ u)
  exact ⟨h.clear, fun i u => e i u ▸ h.desk i u, fun i run x y l v => ⟨(h.marks i run x y l v).1.imp_right fun w => ⟨w.1, w.2.trans_le (lvl_up D j i)⟩, (h.marks i run x y l v).2⟩,
    fun i => ⟨(h.line i).1, fun k x => ((h.line i).2 k x).trans_le (age_mono (lvl_up D j i))⟩, h.trusted, h.old, h.new, h.ran, h.took,
    fun i u => e i u ▸ h.approved i u, fun i u => e i u ▸ h.first i u, fun i u => e i u ▸ h.fourth i u⟩
theorem Runs.next {n c} (h : Runs d St w₁ w₄ k₀ n univ c) : Runs d St w₁ w₄ k₀ (n + 1) ∅ c :=
  ⟨h.clear, fun j => lvl_next n j ▸ h.desk j, fun i run x y l v => lvl_next n i ▸ h.marks i run x y l v, fun j => lvl_next n j ▸ h.line j, h.trusted, h.old, h.new, h.ran, h.took,
    fun j => lvl_next n j ▸ h.approved j, fun j => lvl_next n j ▸ h.first j, fun j => lvl_next n j ▸ h.fourth j⟩
theorem Runs.may {n D c j} (h : Runs d St w₁ w₄ k₀ n D c) (hi : j ∈ S1) (hj : j ∉ D) (wh : ∀ n j, RunSix.Whole (feed n j)) : Moves c j (moveAt (moved k₀) feed n j) (orderAt (moved k₀) feed n j) := by
  unfold moveAt orderAt
  split_ifs with c₁ c₂
  · obtain ⟨r, e⟩ := (h.desk j hi).named
    exact .batch _ (d, r) hi rfl (by simp [e])
  · refine .say _ fun t ⟨o, l, m⟩ => ?_
    have := (h.marks j 0 (.inl t) o l (List.mem_map.2 ⟨_, List.mem_map.2 ⟨_, m, rfl⟩, rfl⟩)).1
    rw [lvl_out hj] at this
    exact this.elim nofun fun v => by omega
  · exact .feed _ _ fun k z e => by obtain ⟨_, _, _, _, u⟩ := wh _ _ k z e; rw [u]; simp
theorem runs_start {c : Board} (h : Begun k₀ d c) : Runs d St w₁ w₄ k₀ 0 ∅ c := by
  have lv (j) : lvl 0 ∅ j = 0 := lvl_out (notMem_empty j)
  have no (j) : ages (seen c) j two = [] := List.filterMap_eq_nil_iff.2 fun e m => by
    rcases e with ⟨i, run, x, ⟨_, _, _ | ⟨t, r, k⟩, _, _, _, _⟩, l⟩ | _
    · rfl
    · exact if_neg fun u => ((h.marks _ _ _ _ _ m).2 _ rfl).elim (fun v => absurd (congrFun (u.2.symm.trans v.2) 0) (by decide)) fun v => absurd (congrFun (u.2.symm.trans v.2) 0) (by decide)
    · rfl
  refine ⟨h.clear, fun j u => ?_, fun _ _ _ _ _ v => ⟨.inl (h.marks _ _ _ _ _ v).1, fun z w => ((h.marks _ _ _ _ _ v).2 z w).imp_right .inl⟩, fun j => ⟨h.line j, by rw [no]; nofun⟩,
    h.trusted, h.old, h.new, h.ran, h.took, fun j _ h => by rw [lv] at h; omega, fun j _ h => by rw [lv] at h; omega, fun j _ h => by rw [lv] at h; omega⟩
  rw [lv]; exact ⟨(h.desk j u).1, fun _ => (h.desk j u).2.1, (h.desk j u).2.2, by omega⟩
theorem Runs.none {n D c} (h : Runs d St w₁ w₄ k₀ n D c) (r) : ¬ Ran (seen c) (.keygen 1) r := fun ⟨_, _, _, _, _, _, m, e⟩ => by
  rcases (h.marks _ _ _ _ _ m).2 _ e with u | u | u
  exacts [absurd (MoulinHelped.Task.keygen.inj u.1) (by decide), (nomatch u.1), (nomatch u.1)]
/-- The moves of the whole run. -/
theorem runs_at (ok : Path (moved k₀) d T feed St w₁ w₄) (pl : Plain tK T₀) {l₀ : List (Sit × Bid)} (h₀ : ∀ m, Begun k₀ d (after (tbl Chain.table T₀ T m) l₀ start)) :
    ∃ l, (∀ x ∈ l, (∃ y ∈ l₀, x.2 = .inr y.2) ∨ ∃ n < 25, x.2 = moveAt (moved k₀) feed n x.1) ∧ ∀ m, Runs d St w₁ w₄ k₀ 25 ∅ (told (tbl Chain.table T₀ T m) l start) := by
  refine all_rounds (N := 25) (X := fun n D => ∃ l, (∀ x ∈ l, (∃ y ∈ l₀, x.2 = .inr y.2) ∨ ∃ n < 25, x.2 = moveAt (moved k₀) feed n x.1) ∧ ∀ m, Runs d St w₁ w₄ k₀ n D (told (tbl Chain.table T₀ T m) l start))
    (fun n hn D j hj ⟨l, s, h⟩ => ?_) (fun n _ ⟨l, s, h⟩ => ⟨l, s, fun m => (h m).next⟩) ⟨l₀.map fun x => (x.1, .inr x.2), fun x u => ?_, fun m => ?_⟩ 25 le_rfl
  · by_cases hi : j ∈ S1
    swap; · exact ⟨l, s, fun m => (h m).skip hi⟩
    refine ⟨l ++ [(j, moveAt (moved k₀) feed n j)], fun x u => (List.mem_append.1 u).elim (s x) fun u => .inr ⟨n, hn, by rw [List.mem_singleton.1 u]⟩, fun m => ?_⟩
    have h := h m
    rw [told_snoc]
    generalize told _ l start = c at h ⊢
    obtain ⟨u, u', e, cl⟩ := follows (g := Chain.table) (T := T₀) (T' := T) (m := m) c j _ _ h.clear (h.may (feed := feed) hi hj ok.whole)
    have dk := h.desk j hi; rw [lvl_out hj] at dk
    obtain ⟨d₁, d₂, d₄, d₅⟩ := moves (m := m) ok pl hi hn dk
    dsimp only
    rw [e]
    exact h.step hj cl d₁ d₂.1 d₂.2 d₄ d₅
  · obtain ⟨y, w, rfl⟩ := List.mem_map.1 u
    exact .inl ⟨y, w, rfl⟩
  · rw [told_bids]; exact runs_start (h₀ m)
attribute [local irreducible] pickOffset digest in
theorem fixed_finish (t : Task Tri) (key msg d w₁ w₄) : fixed Chain.table (Keys.Making.finish t key msg d w₁ w₄) = .pure (eval Chain.table (Keys.Making.finish t key msg d w₁ w₄)) := by
  refine Hop.fixed_eval _ ?_
  unfold Keys.Making.finish
  exact Hop.noDraw_bind (Hop.noDraw_call _) fun _ => Hop.noDraw_bind (Keys.Making.Seen.still_digest _ _) fun _ => Hop.noDraw_bind (Keys.Making.Seen.still_pick _ _ _ _) fun _ => Hop.noDraw_pure _
theorem Runs.ends {c : Board} (h : Runs d St w₁ w₄ k₀ 25 ∅ c) {σ} (sg : eval Chain.table (Keys.Making.finish (tb (moved k₀)) (moved k₀) [] (fun _ => []) w₁ w₄) = some σ) (sh : ∀ j ∈ S1, w₄ j ≠ List.replicate 7040 0) :
    Budget (seen c) ∧ Capped (seen c) ∧ ¬ RealKem.Twice kem W (asRead c) ∧ ¬ Split c ∧ Excused (seen c) (moved k₀) [] ∧ ¬ Excused (seen c) (moved k₀) [0] ∧
      Yielded Chain.table (seen c) (tb (moved k₀)) (moved k₀) [] two σ := by
  have lv (j) : lvl 25 ∅ j = 25 := lvl_out (notMem_empty j)
  have ran {t rid} (v : Ran (seen c) t rid) : t = tK ∧ rid = 0 ∨ t = tH k₀ ∧ rid = one ∨ t = tb (moved k₀) ∧ rid = two := let ⟨_, _, _, _, _, _, m, e⟩ := v; (h.marks _ _ _ _ _ m).2 _ e
  have clean (j) : ¬ (seen c).Corrupt j := fun u => by
    obtain ⟨e, u, w⟩ := List.mem_map.1 u
    obtain ⟨e', u', rfl⟩ := List.mem_map.1 u
    cases e' with
    | step => cases w
    | corrupt => cases w; exact h.clear.clean _ u'
  have one' (P : Dig → Prop) (x) (h : ∀ y, P y → y = x) : {y | P y}.ncard ≤ 1 := (Set.ncard_le_ncard (t := {x}) h).trans (Set.ncard_singleton x).le
  have se := signers_eq (moved k₀)
  refine ⟨fun t rid v => ?_, ⟨⟨one' _ 0 fun y ⟨_, v⟩ => ?_, one' _ one fun y ⟨_, _, _, v⟩ => ?_⟩, fun _ _ _ _ _ _ v => (h.marks _ _ _ _ _ v).1.elim nofun (nomatch ·.1), h.trusted⟩,
    fun ⟨i, _, x, u, y, v, _, w⟩ => w ((h.clear.made i x u).trans (h.clear.made i y v).symm), fun ⟨i, _, x, u, y, v, q, w⟩ => w ((h.clear.tops i x u).trans (q ▸ (h.clear.tops i y v).symm)),
    ⟨moved k₀, (tb (moved k₀)).signers, [0], h.new, rfl, rfl, rfl, se.le, by rw [se]; rfl, fun j u => ⟨j, rfl, 0, h.approved j (se ▸ (mem_sdiff.1 u).1) (by rw [lv]; omega)⟩⟩,
    fun ⟨key', P, ts, _, _, _, _, _, big, ap⟩ => ?_, se ▸ ⟨j₃, by decide⟩, se, w₁, w₄, fun i m => ⟨h.first i (se ▸ m) (by rw [lv]; omega), h.fourth i (se ▸ m) (by rw [lv]; omega), sh i (se ▸ m)⟩, ?_⟩
  · rcases ran v with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨⟨0, by decide⟩, mem_union_left _ (show _ ∈ Tri.members 0 by decide), clean _, (h.line _).1 _⟩
    · exact ⟨⟨0, by decide⟩, mem_union_left _ (show _ ∈ Tri.members 0 by decide), clean _, (h.line _).1 _⟩
    · exact ⟨j₃, by show j₃ ∈ (tb (moved k₀)).signers; rw [se]; decide, clean _, (h.line _).1 _⟩
  · exact (ran v).elim (·.2) (·.elim (nomatch ·.1) (nomatch ·.1))
  · exact (ran v).elim (nomatch ·.1) (·.elim (·.2) (nomatch ·.1))
  · obtain ⟨j, m⟩ := card_pos.1 (lt_of_lt_of_le (by decide : 0 < 3) big.ge)
    obtain ⟨i, -, run, _, _, m⟩ := ap j (mem_sdiff.2 ⟨m, notMem_empty _⟩)
    exact (h.marks _ _ _ _ _ m).1.elim nofun fun v => by have := v.1; simp [asked] at this
  · rw [← sg]; exact fixed_finish ..
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Seen.After

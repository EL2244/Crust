import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.FileRun
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.FileCallerStatement
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Filed.CallerProof
/-! # The caller passes the run that signs a key file -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Signing.Filing
open Classical Finset Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinHelped.Sessions (types Mac Memory Need Out Batch Phase hear send pairOf)
open MoulinHelped.ByteMove.Two (Tri Sit tb zeros commonOf privateOf listOf handOf sumOf Plain ownOf outOf)
open MoulinHelped.ByteMove.Two (trio_on0 trio_ok)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open MoulinHelped.Sealed.OnBytes.Keys.Making.Seen
open MoulinHelped.Sealed.OnBytes.Run.Later (Sequel request)
variable {key : KeyInfo} {v : Sit → Vals} {U : Sequel} {j : Sit} {n : ℕ} {a : (x : Wish Tri) → x.Ans} {γ : (z : OnBytes.Oracle Tri) → OnBytes.Oracle.Ans Tri z} {T : Table Tri}



/-- The moves as offers, with one report for approvals. -/
def offering (report : Bytes) : List (Sit × (Command (types Tri Unit) ⊕ Bid)) → Prog (Filed.Offer kem Tri) Filed.Offer.Reply Unit
  | [] => .ret ()
  | (i, .inl (.sign r)) :: l => .ask (.approve i 0 r roster report) fun _ => offering report l
  | (i, x) :: l => .ask (.move (.step i 0 x)) fun _ => offering report l
/-- The notes hold the stores of the log and of the machines, and no party went astray. -/
def Noting (l : Kept) (c : Board) : Prop := (∀ z, z ∈ l ↔ Filed.Noted c.log.events z) ∧ ¬ Filed.Astray c.log ∧ ∀ i, ∀ z ∈ (c.state i).2.2, z ∈ l
theorem offered (o : (z : Octet Tri) → Octet.Ans Tri z) {report} (br : Brief [report, roster]) (hz : Filed.Holds report (zeros 64) key)
    (co : cohortIn report = List.ofFn (o (.inr (.inl (hashIn "cohort" [roster]))) : Dig)) (l' l) : ∀ (s : Filed.Notes) (c : Board), Noting s.seen c →
      (∀ x ∈ l, joining x.2 = none ∧ ∀ r, x.2 = .inl (.sign r) → r.msg = 255 :: List.ofFn (o (.inr (.inl (hashIn "holds" [report]))) : Dig) ∧ (zeros 64, key, roster) ∈ s.seen) →
      ∃ s', Noting s'.seen (told o l c) ∧ (eval o (((offering report (l ++ l')).serve (Filed.serve false) s).serve rule.answer c)).2 =
        (eval o (((offering report l').serve (Filed.serve false) s').serve rule.answer (told o l c))).2 := by
  induction l with
  | nil => exact fun s c h _ => ⟨s, h, rfl⟩
  | cons x l ih =>
    intro s c h v
    obtain ⟨i, b⟩ := x
    obtain ⟨z₀, a₀⟩ := v _ (.head _)
    obtain ⟨k₁, k₂⟩ := Filed.shape_keeps h.1 h.2.1 (fun p task period seed k old new e => by dsimp only at z₀; rw [e] at z₀; cases z₀)
      (kept_eval o (Filed.answer_shape (R := rule) i 0 b c))
    have go (fl) : ∃ s', Noting s'.seen (told o ((i, b) :: l) c) ∧ (eval o ((Filed.stepping i 0 b { s with filed := fl } >>= fun r =>
        (offering report (l ++ l')).serve (Filed.serve false) r.2).serve rule.answer c)).2 = (eval o (((offering report l').serve (Filed.serve false) s').serve rule.answer (told o ((i, b) :: l) c))).2 := by
      obtain ⟨s', h', e⟩ := ih { s with seen := _ ++ s.seen, filed := fl } _ ⟨k₁, k₂, fun j z m => List.mem_append.2 ((kept_eval o (Filed.kept_step (R := rule) i 0 b c) j z m).imp_right (h.2.2 j z))⟩
        fun x m => ⟨(v x (.tail _ m)).1, fun r u => ((v x (.tail _ m)).2 r u).imp_right (List.mem_append_right _)⟩
      exact ⟨s', by rw [told_cons]; exact h', (congrArg Prod.snd (eval_bind o (rule.answer (.step i 0 b) c) _)).trans (e.trans (by rw [told_cons]))⟩
    have ak {β γ} (q : Octets Tri γ) (k : γ → Filed.Moving kem Tri β) : eval o ((Filed.asking q >>= k).serve rule.answer c) = eval o ((k (eval o q)).serve rule.answer c) := by
      induction q with
      | ret => rfl
      | draw q f ih => exact ih _
      | ask z f ih => exact ih _
    have plain (n' : ∀ r, b ≠ .inl (.sign r)) : Filed.serve false (.move (.step i 0 b)) s = Filed.stepping (K := kem) i 0 b s := if_neg (by dsimp only at z₀; rw [z₀]; simp [n'])
    rcases b with (r | r | r | r) | b
    case inl.sign =>
      obtain ⟨s', e₂, e₃⟩ := go ((r.msg, roster, report) :: s.filed)
      refine ⟨s', e₂, Eq.trans ?_ e₃⟩
      show (eval o (Prog.serve rule.answer (Filed.serve false (.approve i 0 r roster report) s >>= _) c)).2 = _
      rw [Filed.serve, LawfulMonad.bind_assoc]
      refine (congrArg Prod.snd (ak (fn (hashIn "holds" [report])) _)).trans ?_
      rw [LawfulMonad.bind_assoc]
      refine (congrArg Prod.snd (ak (fn (hashIn "cohort" [roster])) _)).trans ?_
      rw [if_pos ⟨by simp, br, (a₀ r rfl).1, co, _, (a₀ r rfl).2, rfl, hz⟩]; rfl
    all_goals
      obtain ⟨s', e₂, e₃⟩ := go s.filed
      exact ⟨s', e₂, (congrArg (fun q => (eval o (Prog.serve rule.answer (q >>= _) c)).2) (plain nofun)).trans e₃⟩
set_option exponentiation.threshold 2100 in
theorem passes : FilePasses := by
  obtain ⟨S, ok⟩ := plot
  obtain ⟨U, ok'⟩ := Run.Later.sequel S.key S.v ok.home fun _ => rfl
  obtain ⟨l₀, l, a, b, h⟩ := runs_split ok ok'
  obtain ⟨h₀, h⟩ := h 0
  let o : (z : Octet Tri) → Octet.Ans Tri z := tbl S.g S.T U.T 0
  have nt : (255 :: List.ofFn (funs S.T U.T (hashIn "holds" [reported S.key])) : Bytes) = note := by rw [holds_zero, ← zeros_eq]; rfl
  have short : (reported S.key).length < 2 ^ 64 := (reported_short S.key).trans (by norm_num)
  have br : Brief [reported S.key, roster] := ⟨by simp, List.forall_mem_cons.2 ⟨short, List.forall_mem_singleton.2 (by rw [lists_roster.2.1, trio_on0]; decide)⟩⟩
  have co : cohortIn (reported S.key) = List.ofFn (o (.inr (.inl (hashIn "cohort" [roster]))) : Dig) := by
    rw [show (o (.inr (.inl (hashIn "cohort" [roster]))) : Dig) = (0 : Dig) from cohort_zero _, ← zeros_eq, cohortIn, reported, reportOn, MoulinHelped.Byte.decode_encode _ (short.trans (Nat.pow_lt_pow_right (by norm_num) (by norm_num)))]; rfl
  have off := offered (key := S.key) o br ⟨_, _, _, rfl⟩ co
  obtain ⟨s₁, h₁, e₁⟩ := off (l ++ []) l₀ {} start ⟨fun _ => ⟨nofun, fun ⟨_, _, _, _, _, u, _⟩ => nomatch u⟩,
    fun ⟨a, _, _, _, _, _, _, _, _, _, _, _, _, e, _⟩ => (by cases a <;> cases e), fun _ _ u => nomatch u⟩ fun x m => by
      obtain ⟨n, -, e⟩ := a x m
      rw [e]; unfold bid; split_ifs <;> exact ⟨rfl, nofun⟩
  obtain ⟨s₂, h₂, e₂⟩ := off [] l s₁ _ h₁ fun x m => by
    obtain ⟨n, -, e⟩ := b x m
    rw [e]; unfold moveAt; split_ifs
    exacts [⟨rfl, nofun⟩, ⟨rfl, fun r u => by
      cases u
      obtain ⟨r, e⟩ := (h₀.desk s0).named
      exact ⟨nt.symm, h₁.2.2 s0 _ (by rw [h₀.clear.kept, keptOf, e]; exact .head _)⟩⟩, ⟨rfl, nofun⟩, ⟨rfl, nofun⟩]
  let B := offering (reported S.key) (l₀ ++ (l ++ []))
  have e : (eval o ((Filed.behind (fun _ => B) (([], ()), fun _ => none)).serve rule.answer start)).2 = told o l (told o l₀ start) := by
    rw [Filed.behind, MoulinHelped.Threshold.serve_map' _ Prod.fst, eval_map]
    exact e₁.trans e₂
  obtain ⟨e₁, e₂, e₃, e₄, e₀, e₅, e₇⟩ := h.ends ok' ok.home
  refine ⟨Tri, kem, S.g, funs S.T U.T, spares S.T U.T, fun _ => B, S.key, reported S.key, one, Run.Later.signature S.key, trio_ok, kem_sized, MoulinHelped.ByteMove.Wit.plain_fail, fun _ => (by decide : 0 < 2), rfl,
    eval o ((Filed.behind (fun _ => B) (([], ()), fun _ => none)).serve rule.answer start), ?_, ?_⟩
  · rw [show (Filed.behind fun _ => B) = fun _ => Filed.behind (fun _ => B) (([], ()), fun _ => none) from rfl, Model.play, Hop.fixed_bind]
    refine (PMF.mem_support_bind_iff ..).2 ⟨(([], ()), start.state, start.shared), ?_, by rw [show Tri.corrupt = ∅ from rfl, toList_empty]; exact Run.eval_mem _ _⟩
    refine (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, ?_⟩
    refine (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, ?_⟩
    exact (PMF.mem_support_bind_iff ..).2 ⟨seed, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff ..).2 rfl⟩
  dsimp only
  rw [nt, e]
  exact ⟨e₁, e₂, e₃, e₄, e₀, h₂.2.1, e₅, ok.table ▸ e₇, ok.table ▸ Run.Later.valid S.key note, h.keeps (g := S.g), fun i u => h.bid i (by rw [lvl_out (notMem_empty i)]; omega) u⟩
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Signing.Filing
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Signing
theorem file_passes : FilePasses := Filing.passes
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Signing

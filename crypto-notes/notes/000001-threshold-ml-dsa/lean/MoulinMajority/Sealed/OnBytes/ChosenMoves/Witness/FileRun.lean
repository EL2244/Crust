import MoulinMajority.Sealed.OnBytes.ChosenMoves.Witness.Signs
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Witness.FileStatement
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Filed.CallerProof
/-! # The phase for a key file opens -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Making.Seen
open Classical Finset Common Common.Threshold Shared.Games Moulin.Proof
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Sessions (types Mac Memory Need Out Batch Phase hear send)
open MoulinMajority.ByteMove.Hand (Tri Sit tK tH zeros commonOf privateOf listOf handOf sumOf Plain)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open MoulinMajority.ByteMove.Hand (Sc lvl all_rounds lvl_self lvl_out lvl_other lvl_next)
open MoulinMajority.Witness.More (fineTable)
open MoulinMajority.Witness (servedLog servedW)
open MoulinMajority.Linking (Follows)
open MoulinMajority.Sealed.Seen (eval_send eval_asked)
variable {U : Sequel}

/-- The request and the report for the key file. -/
def filing (key : KeyInfo) : Request (types Tri Unit) := { asked key with msg := 255 :: zeros 64 }
def reported (key : KeyInfo) : Bytes := encode [List.ofFn (hashAt 1), zeros 64, List.ofFn key.rho, MoulinMajority.pack [(true, 1536)] (ofQ (nth key.t)), text "moulin-m-1", []]
theorem encode_le {n : ℕ} (hn : n < 2 ^ 20) {parts : List Bytes} (v : ∀ p ∈ parts, p.length ≤ n) : (encode parts).length ≤ parts.length * (257 + n) := by
  induction parts with
  | nil => simp [MoulinMajority.Byte.encode_nil]
  | cons a p ih =>
    have a1 := v a List.mem_cons_self; have a2 := ih fun _ m => v _ (List.mem_cons_of_mem _ m)
    have a3 := MoulinMajority.Byte.lenBytes_lt (L := a.length) ((a1.trans_lt hn).trans (Nat.pow_lt_pow_right (by norm_num) (by norm_num)))
    rw [MoulinMajority.Byte.encode_cons]; simp only [List.length_append, List.length_cons, List.length_reverse, MoulinMajority.Byte.le_length, Nat.add_mul]; omega
theorem reported_short (key) : (reported key).length < 2 ^ 15 := lt_of_le_of_lt (encode_le (n := 4416) (by norm_num) (by
  simp only [List.forall_mem_cons]; exact ⟨by simp, by simp [zeros], by simp, by rw [MoulinMajority.Byte.pack_length]; decide, by decide, by simp, nofun⟩)) (by simp)
/-- The moves as offers, with one file for each new party and one report for approvals. -/
def offering (report report' : Bytes) (σ : Sig) : List (Sit × (Command (types Tri Unit) ⊕ Bid)) → Prog (Filed.Offer kem Tri) Filed.Offer.Reply Unit
  | [] => .ret ()
  | (i, .inr (.open p task period seed (some key) old new)) :: l => .ask (.join i 0 p task period seed key key old report σ new) fun _ => offering report report' σ l
  | (i, .inl (.sign r)) :: l => .ask (.approve i 0 r (roster 1) report') fun _ => offering report report' σ l
  | (i, x) :: l => .ask (.move (.step i 0 x)) fun _ => offering report report' σ l
/-- The notes hold the stores of the log and of the machines, and no party went astray. -/
def Noting (l : Kept) (c : Board) : Prop := (∀ z, z ∈ l ↔ Filed.Noted c.log.events z) ∧ ¬ Filed.Astray c.log ∧ ∀ i, ∀ z ∈ (c.state i).2.2, z ∈ l
theorem offered (o : Answers) {key key' σ report report'} (br : Brief [report, roster 0]) (br' : Brief [report', roster 1]) (hz : Filed.Holds report (zeros 64) key) (hz' : Filed.Holds report' (zeros 64) key')
    (co : cohortIn report = List.ofFn (o (.inr (.inl (hashIn "cohort" [roster 0]))) : Dig)) (co' : cohortIn report' = List.ofFn (o (.inr (.inl (hashIn "cohort" [roster 1]))) : Dig))
    (val : ∀ m, eval o ((onBytes kem Tri).verify ([], ()) (key.rho, high key.t) m σ)) (l' l) : ∀ (s : Filed.Notes) (c : Board), Noting s.seen c →
      (∀ x ∈ l, (∀ p task period seed k old new, x.2 = .inr (.open p task period seed (some k) old new) →
        (((decodeParts task).getD []).getD 5 [], k, old) = (zeros 64, key, roster 0) ∧ (zeros 64, key, roster 0) ∈ s.seen) ∧
        ∀ r, x.2 = .inl (.sign r) → r.msg = 255 :: List.ofFn (o (.inr (.inl (hashIn "holds" [report']))) : Dig) ∧ (zeros 64, key', roster 1) ∈ s.seen) →
      ∃ s', Noting s'.seen (told o l c) ∧ (eval o (((offering report report' σ (l ++ l')).serve (Filed.serve false) s).serve rule.answer c)).2 =
        (eval o (((offering report report' σ l').serve (Filed.serve false) s').serve rule.answer (told o l c))).2 := by
  induction l with
  | nil => exact fun s c h _ => ⟨s, h, rfl⟩
  | cons x l ih =>
    intro s c h v
    obtain ⟨i, b⟩ := x
    obtain ⟨z₀, a₀⟩ := v _ (.head _)
    obtain ⟨k₁, k₂⟩ := Filed.shape_keeps h.1 h.2.1 (fun p task period seed k old new e => by have := z₀ p task period seed k old new e; exact this.1 ▸ this.2)
      (leaves_at (Filed.answer_shape (R := rule) i 0 b c) _ (eval_mem o _))
    have go (fl) : ∃ s', Noting s'.seen (told o ((i, b) :: l) c) ∧ (eval o ((Filed.stepping i 0 b { s with filed := fl } >>= fun r =>
        (offering report report' σ (l ++ l')).serve (Filed.serve false) r.2).serve rule.answer c)).2 = (eval o (((offering report report' σ l').serve (Filed.serve false) s').serve rule.answer (told o ((i, b) :: l) c))).2 := by
      obtain ⟨s', h', e⟩ := ih { s with seen := _ ++ s.seen, filed := fl } _ ⟨k₁, k₂, fun j z m => List.mem_append.2 ((leaves_at (Filed.kept_step (R := rule) i 0 b c) _ (eval_mem o _) j z m).imp_right (h.2.2 j z))⟩
        fun x m => ⟨fun p task period seed k old new u => ((v x (.tail _ m)).1 p task period seed k old new u).imp_right (List.mem_append_right _),
          fun r u => ((v x (.tail _ m)).2 r u).imp_right (List.mem_append_right _)⟩
      exact ⟨s', by rw [told_cons]; exact h', (congrArg Prod.snd (eval_bind o (rule.answer (.step i 0 b) c) _)).trans (e.trans (by rw [told_cons]))⟩
    have ak {β γ} (q : Octets Tri γ) (k : γ → Filed.Moving kem Tri β) : eval o ((Filed.asking q >>= k).serve rule.answer c) = eval o ((k (eval o q)).serve rule.answer c) := by
      induction q with
      | ret => rfl
      | draw q f ih => exact ih _
      | ask z f ih => exact ih _
    have plain (n : joining b = none) (n' : ∀ r, b ≠ .inl (.sign r)) : Filed.serve false (.move (.step i 0 b)) s = Filed.stepping (K := kem) i 0 b s := if_neg (by rw [n]; simp [n'])
    rcases b with (r | r | r | r) | ⟨p, task, period, seed, _ | key₁, old, new⟩ | _ | _ | _
    case inl.sign =>
      obtain ⟨s', e₂, e₃⟩ := go ((r.msg, roster 1, report') :: s.filed)
      refine ⟨s', e₂, Eq.trans ?_ e₃⟩
      show (eval o (Prog.serve rule.answer (Filed.serve false (.approve i 0 r (roster 1) report') s >>= _) c)).2 = _
      rw [Filed.serve, LawfulMonad.bind_assoc]
      refine (congrArg Prod.snd (ak (fn (hashIn "holds" [report'])) _)).trans ?_
      rw [LawfulMonad.bind_assoc]
      refine (congrArg Prod.snd (ak (fn (hashIn "cohort" [roster 1])) _)).trans ?_
      rw [if_pos ⟨by simp, br', (a₀ r rfl).1, co', _, (a₀ r rfl).2, rfl, hz'⟩]; rfl
    case inr.open.some =>
      obtain ⟨s', e₂, e₃⟩ := go s.filed
      refine ⟨s', e₂, Eq.trans ?_ e₃⟩
      obtain ⟨e₀, m⟩ := z₀ _ _ _ _ _ _ _ rfl
      obtain ⟨e₁, e₄⟩ := Prod.mk.inj e₀
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e₄
      show (eval o (Prog.serve rule.answer (Filed.serve false (.join i 0 p task period seed key₁ key₁ (roster 0) report σ new) s >>= _) c)).2 = _
      rw [Filed.serve, LawfulMonad.bind_assoc]
      refine (congrArg Prod.snd (ak (fn (hashIn "holds" [report])) _)).trans ?_
      rw [LawfulMonad.bind_assoc]
      refine (congrArg Prod.snd (ak (fn (hashIn "cohort" [roster 0])) _)).trans ?_
      dsimp only
      rw [LawfulMonad.bind_assoc, ak, if_pos ⟨by simp, val _, br, co, ⟨_, m, rfl⟩, e₁ ▸ hz⟩, Filed.starting, if_pos (e₁ ▸ m)]; rfl
    all_goals
      obtain ⟨s', e₂, e₃⟩ := go s.filed
      exact ⟨s', e₂, (congrArg (fun q => (eval o (Prog.serve rule.answer (q >>= _) c)).2) (plain rfl nofun)).trans e₃⟩
theorem file_step (ok : U.Batch) {j : Sit} (hj : j ∈ new) {a : (x : Wish Tri) → x.Ans} {T} (q₀ : Quiet fineTable T j a) (q : Calm U.T j a) {d : Desk Tri} (h : Placed U 20 j d) :
    let y := eval a (({ d with armed := [filing U.key] } : Desk Tri).step j W (.inr (.feed 2 (.sign 0 (encode [List.ofFn two, counted [0], 255 :: zeros 64, reported U.key])))))
    y.1.mark = some (tB U.key, two, 19) ∧ y.1.trusts = none ∧ ∃ w, y.1.word = .octets w := by
  obtain ⟨x, hx, sh, nw, st⟩ := h.batch (by omega)
  have lr := reported_short U.key
  have dc : decodeParts (encode [List.ofFn two, counted [0], 255 :: zeros 64, reported U.key]) = some [List.ofFn two, counted [0], 255 :: zeros 64, reported U.key] :=
    MoulinMajority.Byte.decode_encode _ (lt_of_le_of_lt (encode_le (n := 2 ^ 15) (by norm_num) (by
      simp only [List.forall_mem_cons]
      exact ⟨by simp, by decide, by simp [zeros], lr.le, nofun⟩)) ((show 4 * (257 + 2 ^ 15) < 2 ^ 18 by norm_num).trans (Nat.pow_lt_pow_right (by norm_num) (by norm_num))))
  have fl (z) : filed W x.proc (.sign 0 (encode [List.ofFn two, counted [0], 255 :: zeros 64, reported U.key])) z = .sign 0 (filing U.key) := by
    simp only [filed, dc, st.task, st.parts, (st.named (by decide)).1]
    exact if_pos ⟨rfl, rfl, [], rfl⟩
  obtain ⟨b₀, b, bt, tk, ph, p1, tb, rs, own⟩ := st.ready rfl
  have inner {g : (z : Need Tri) → z.Ans} : ∃ u y m', eval g (MoulinMajority.Sessions.step (formOf W).level j [(j, U.key, U.v j)] 0 x.proc.memory 1 (.inl (.sign (filing U.key)))) = ((.sent u, y), m') ∧ m'.batch.isSome := by
    simp only [MoulinMajority.Sessions.step, filing, asked, bt, ph, Option.elim, MoulinMajority.Sessions.sign, tb, rs, tk]
    rw [if_pos ⟨p1, by trivial, by trivial, nofun, by decide, by simp, fun τ u => by rw [List.mem_singleton.1 u]; exact (ok.ready j hj).2⟩, eval_bind, eval_proceed]
    erw [eval_send]
    exact ⟨_, _, _, rfl, by simp [bt]⟩
  obtain ⟨u, y, m', e, bs⟩ := inner (g := fun z => eval (wants a x.ring) (needs j (formOf W) x.proc.rid 0 (faceOf x.proc.memory 1) z))
  obtain ⟨tags, e'⟩ := eval_inner (wants a x.ring) x.proc [(j, U.key, U.v j)] 0 0 0 1 _ e
  have tk' : ∃ c : Proc Tri, eval a (x.take j W [filing U.key] (eval a (x.reads j W (.sign 0 (encode [List.ofFn two, counted [0], 255 :: zeros 64, reported U.key]))))) =
      some (.clear u tags, { x with proc := c }, none) ∧ c.depth ≠ 0 ∧ c.t = tB U.key ∧ c.rid = two := by
    rw [(on_batch x st.task).1, eval_map, fl, (on_batch x st.task).2, eval_map, eval_olds, sh, Proc.take, if_neg (by simp [st.live])]
    rw [if_pos ⟨by simp [ready, ph, rs], .head _⟩]
    show ∃ c, Option.map _ (eval _ (want (.hash (.opening x.proc.th [0] _)) >>= _)) = _ ∧ _
    rw [eval_bind, show eval (wants a x.ring) (want (.hash (.opening x.proc.th [0] _))) = (0 : Dig) from q.opening .., eval_bind]
    erw [e']
    exact ⟨_, rfl, by simp [Proc.depth, bs], st.task, (st.named (by decide)).1⟩
  obtain ⟨c, e₁, dp, ct, cr⟩ := tk'
  simp only [Desk.step, Desk.give, Option.mem_def.1 hx, Option.elim, eval_bind, e₁, eval_pure, if_neg dp, ct, cr, st.age]
  exact ⟨rfl, trivial, _, rfl⟩
theorem file_of (keyPart : KeyPart) (batchPart : BatchPart) (phasePart : PhasePart) : FileOpens := by
  obtain ⟨S, S', ok, ok', t₁, t₂, home, g₂, T₂, k₂, s₁, s₂, fine, t0, α, α', α0, α0', li, li'⟩ := keyPart formPart
  obtain ⟨U₀, e₁, e₂, b₀, f₀⟩ := batchPart S'.key S'.v α' (by rw [k₂]) li'
  obtain ⟨BW, qW, σ, ph⟩ := phasePart U₀ α' b₀ f₀ (by rw [e₁, k₂]; exact t0) α0' (e₂ ▸ li')
  let U : Sequel := { U₀ with BW := BW, qW := qW, σ := σ }
  have bt : U.Batch := ⟨b₀.home, b₀.plain, b₀.first, b₀.done, b₀.early, b₀.enter, b₀.late, b₀.ready, b₀.echo⟩
  have uk : U.key = { S.key with runNo := 1, committee := 1 } := e₁.trans k₂
  obtain ⟨l₀, h₀⟩ := handedV ok ok' t₁ t₂ home g₂ T₂ k₂ s₁ s₂
  obtain ⟨f, s, tz, tb⟩ := tableNext S.T U.T U.key (t₁ ▸ ok.ok.plain) bt.plain
  have first (m) : Handed' S.key U.key S.v U.v (after (tableWith fineTable f s m) l₀ start) := by
    obtain ⟨a, q, -, st⟩ := tb m
    have := (h₀ _ a (fun c i b x cl g => st c i _ _ cl (.old _ _ g)) fun j => fine ▸ (q j).1).2.2.1
    rwa [← e₁, ← e₂] at this
  have firstV (m) : toldV (tableWith fineTable f s m) (l₀.map fun x => (x.1, .inr x.2)) start = after (tableWith fineTable f s m) l₀ start ∧ GatedAt 1 (seen (after (tableWith fineTable f s m) l₀ start)) := by
    obtain ⟨a, q, -, st⟩ := tb m
    have := h₀ _ a (fun c i b x cl g => st c i _ _ cl (.old _ _ g)) fun j => fine ▸ (q j).1
    exact ⟨this.1, this.2.1⟩
  have all := all_rounds (N := 20) (X := fun n D => ∃ l, (∀ x ∈ l, joining x.2 = none ∧ ∀ r, x.2 ≠ .inl r) ∧ ∀ m, let c₀ := after (tableWith fineTable f s m) l₀ start; Runs U S.key c₀ n D (told (tableWith fineTable f s m) l c₀))
    (fun n hn D j hD ⟨l, hl, h⟩ => by
      by_cases hj : j ∈ new
      swap
      · exact ⟨l, hl, fun m => (h m).same fun i => by by_cases e : i = j; exacts [by rw [e, lev, lev, if_neg hj, if_neg hj], lev_other e]⟩
      refine ⟨l ++ [(j, moveAt U n j)], fun x m => (List.mem_append.1 m).elim (hl x) fun m => by
        rw [List.mem_singleton.1 m]; dsimp only; unfold moveAt; rw [if_neg (show ¬ n = 20 by omega)]; split_ifs <;> exact ⟨rfl, nofun⟩, fun m => ?_⟩
      obtain ⟨a, q, -, st⟩ := tb m
      have h := h m
      dsimp only at h ⊢
      generalize after (tableWith fineTable f s m) l₀ start = c₀ at h ⊢
      rw [told_append, told_cons]
      generalize told (tableWith fineTable f s m) l c₀ = c at h ⊢
      obtain ⟨u, w, e, cl⟩ := st c j _ _ h.clear (h.tells hD hj bt.home)
      have dk := h.desk j hj; rw [lev, if_pos hj, lvl_out hD] at dk
      obtain ⟨d₁, d₂, d₃, d₄, d₅⟩ := moves bt ph hj formNext (q j).1 (q j).2 (by omega) dk
      show Runs U S.key c₀ n _ (eval _ (rule.answer (.step j 0 (moveAt U n j)) c)).2
      rw [e]
      exact h.step hD hj cl d₁ d₂ d₃ d₄ d₅)
    (fun n _ ⟨l, hl, h⟩ => ⟨l, hl, fun m => (h m).same fun j => by rw [lev, lev, lvl_next]⟩) ⟨[], nofun, fun m => (first m).runs⟩ 20 le_rfl
  obtain ⟨l, hl, h⟩ := all
  let j₀ : Sit := ⟨0, by decide⟩; let j₁ : Sit := ⟨3, by decide⟩
  let x₁ : Command (types Tri Unit) ⊕ Bid := .inl (.sign (filing U.key))
  let x₂ : Command (types Tri Unit) ⊕ Bid := .inr (.file 2 0 (reported U.key) (encode [List.ofFn two, counted [0], 255 :: zeros 64]))
  have via : (∃ B, ((), told (tableWith fineTable f s 0) (l ++ [(j₁, x₁), (j₁, x₂)]) (after (tableWith fineTable f s 0) l₀ start)) ∈
      (fixed (tableWith fineTable f s 0) (rule.play Tri.corrupt (Filed.behind B))).support) ∧
      ¬ Filed.Astray (told (tableWith fineTable f s 0) (l ++ [(j₁, x₁), (j₁, x₂)]) (after (tableWith fineTable f s 0) l₀ start)).log := by
    obtain ⟨a, q, mem, st⟩ := tb 0
    obtain ⟨-, -, -, -, l₁, l₂, el, n₁, ⟨k₀, n₀⟩, n₂⟩ := h₀ _ a (fun c i b x cl g => st c i _ _ cl (.old _ _ g)) fun j => fine ▸ (q j).1
    let o := tableWith fineTable f s 0; let up (l : List (Sit × Bid)) := l.map fun x => (x.1, (.inr x.2 : Command (types Tri Unit) ⊕ Bid))
    let report := encode [List.ofFn (o (.inr (.inl (hashIn "cohort" [roster 0]))) : Dig), zeros 64, List.ofFn S.key.rho, MoulinMajority.pack [(true, 1536)] (ofQ (nth S.key.t)), text "moulin-m-1", []]
    have short : report.length < 2 ^ 64 := lt_of_le_of_lt (encode_le (n := 4416) (by norm_num) (by
      simp only [List.forall_mem_cons]; exact ⟨List.length_ofFn.trans_le (by norm_num), by simp [zeros], by simp, by rw [MoulinMajority.Byte.pack_length]; decide, by decide, by simp, nofun⟩)) (by simp)
    have short' : (reported U.key).length < 2 ^ 64 := (reported_short U.key).trans (by norm_num)
    have br {y : Bytes} (u : y.length < 2 ^ 64) {ρ} (v : ρ ≤ 1) : Brief [y, roster ρ] := ⟨by simp, List.forall_mem_cons.2 ⟨u, List.forall_mem_singleton.2 ((lists_roster v).2.1.trans_lt (by
      have := card_le_univ (Tri.members ρ); rw [Fintype.card_fin] at this; have e : Tri.n = 6 := rfl; omega))⟩⟩
    have co : cohortIn report = List.ofFn (o (.inr (.inl (hashIn "cohort" [roster 0]))) : Dig) := by
      rw [cohortIn, MoulinMajority.Byte.decode_encode _ (short.trans (Nat.pow_lt_pow_right (by norm_num) (by norm_num)))]; rfl
    have co' : cohortIn (reported U.key) = List.ofFn (o (.inr (.inl (hashIn "cohort" [roster 1]))) : Dig) := by
      rw [show o _ = _ from (tz 0).1, cohortIn, reported, MoulinMajority.Byte.decode_encode _ (short'.trans (Nat.pow_lt_pow_right (by norm_num) (by norm_num)))]; rfl
    have val (m) : eval o ((onBytes kem Tri).verify ([], ()) (S.key.rho, high S.key.t) m U.σ) := by
      have := eval_mem o ((onBytes kem Tri).verify ([], ()) (S.key.rho, high S.key.t) m U.σ)
      have e : fixed o ((onBytes kem Tri).verify ([], ()) (S.key.rho, high S.key.t) m U.σ) = .pure True := by
        show fixed o (Prog.via _ (Prog.via _ _ : Prog _ _ Prop)) = _
        rw [Common.via_via, fixed_through _ fineTable _ fun _ => rfl]
        have := ph.valid m; rw [uk] at this; exact this
      rw [e] at this
      exact of_eq_true ((PMF.mem_support_pure_iff ..).1 this)
    have off := offered (key' := U.key) o (br short (by omega)) (br short' le_rfl) ⟨_, _, _, rfl⟩ ⟨_, _, _, rfl⟩ co co' val
    obtain ⟨s₁, h₁, e₁⟩ := off (up l₂ ++ (l ++ [(j₁, x₁), (j₁, x₂)] ++ [])) (up l₁) {} start ⟨fun _ => ⟨nofun, fun ⟨_, _, _, _, _, u, _⟩ => nomatch u⟩,
      fun ⟨a, _, _, _, _, _, _, _, _, _, _, _, _, e, _⟩ => (by cases a <;> cases e), fun _ _ u => nomatch u⟩
      fun x m => by
        obtain ⟨b, mb, rfl⟩ := List.mem_map.1 m
        exact ⟨fun _ _ _ _ _ _ _ u => (by have := n₁ b mb; rw [Sum.inr.inj u] at this; cases this), nofun⟩
    rw [told_bids] at h₁ e₁
    obtain ⟨s₂, h₂, e₂⟩ := off (l ++ [(j₁, x₁), (j₁, x₂)] ++ []) (up l₂) s₁ _ h₁ fun x m => by
      obtain ⟨b, mb, rfl⟩ := List.mem_map.1 m
      refine ⟨fun p task period seed k old new u => ⟨?_, h₁.2.2 _ _ k₀⟩, nofun⟩
      have u := Sum.inr.inj u
      have := (n₂ b mb).2 (_, k) (by rw [u]; rfl)
      rw [n₀ b mb _ _ _ _ _ _ _ u, (Prod.mk.inj this).1, (Prod.mk.inj this).2]
    rw [told_bids, ← after_append, ← el] at h₂ e₂
    obtain ⟨s₃, h₃, e₃⟩ := off [] (l ++ [(j₁, x₁), (j₁, x₂)]) s₂ _ h₂ fun x m => by
      rcases List.mem_append.1 m with m | m
      · exact ⟨fun _ _ _ _ _ _ _ u => (by have := (hl x m).1; rw [u] at this; cases this), fun r u => ((hl x m).2 _ u).elim⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl <;> refine ⟨nofun, fun r u => ?_⟩ <;> cases u
      obtain ⟨-, -, κ, w⟩ := (first 0).desk j₁ (by decide)
      refine ⟨by rw [show o _ = _ from (tz 0).2 _]; exact congrArg _ (List.ofFn_const ..).symm, h₂.2.2 j₁ _ ?_⟩
      rw [(first 0).clear.kept j₁, keptOf, w]; exact List.mem_map.2 ⟨_, .head _, by rw [show Tri.committee j₁ = 1 by decide]⟩
    let B := offering report (reported U.key) U.σ (up l₁ ++ (up l₂ ++ (l ++ [(j₁, x₁), (j₁, x₂)] ++ [])))
    have e : (eval o ((Filed.behind (fun _ => B) (([], ()), fun _ => none)).serve rule.answer start)).2 = told o (l ++ [(j₁, x₁), (j₁, x₂)]) (after o l₀ start) := by
      rw [Filed.behind, MoulinMajority.Threshold.serve_map' _ Prod.fst, eval_map]
      exact e₁.trans (e₂.trans e₃)
    refine ⟨⟨fun _ => B, ?_⟩, h₃.2.1⟩
    have m := mem (Filed.behind (fun _ => B) (([], ()), fun _ => none))
    rw [show (Filed.behind fun _ => B) = fun _ => Filed.behind (fun _ => B) (([], ()), fun _ => none) from rfl]
    generalize Filed.behind (fun _ => B) _ = p at m e ⊢
    generalize eval (tableWith fineTable f s 0) (p.serve rule.answer start) = y at m e
    exact e ▸ m
  refine ⟨Tri, site, kem, tableWith fineTable f s 0, l₀.map (fun x => (x.1, .inr x.2)) ++ (l ++ [(j₁, x₁), (j₁, x₂)]), S.key, 1, one, MoulinMajority.Witness.trio_ok 2,
    fun _ _ => (List.length_append ..).trans (by rw [List.length_ofFn, List.length_replicate]), even_codes.1, even_codes.2, MoulinMajority.ByteMove.Wit.plain_fail, by rw [home]; decide, _, memV _ _, ?_⟩
  have eV : (eval (tableWith fineTable f s 0) ((telling kem (l₀.map (fun x => (x.1, .inr x.2)) ++ (l ++ [(j₁, x₁), (j₁, x₂)]))).serve ruleV.answer start)).2 =
      told (tableWith fineTable f s 0) (l ++ [(j₁, x₁), (j₁, x₂)]) (after (tableWith fineTable f s 0) l₀ start) := (toldV_append ..).trans (by
    rw [(firstV 0).1]
    exact same_of _ _ _ fun x u z v => (List.mem_append.1 u).elim (fun u => by rw [(hl x u).1] at v; cases v) fun u => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at u; rcases u with rfl | rfl <;> cases v)
  refine ⟨by generalize eval _ (Prog.serve ruleV.answer _ start) = y at eV ⊢; rw [← eV] at via; exact via.1, eV ▸ via.2, ?_⟩
  clear via
  rw [eV, told_append]
  clear eV
  have h := h 0; have h₀ := first 0; have hr := (firstV 0).2
  obtain ⟨a, q, -, st⟩ := tb 0
  dsimp only at h ⊢
  generalize after (tableWith fineTable f s 0) l₀ start = c₀ at h h₀ hr ⊢
  have sf := told_suffix (tableWith fineTable f s 0) l c₀
  generalize told (tableWith fineTable f s 0) l c₀ = c at h sf ⊢
  have hand : Handover (seen c) S.key 1 one := by
    obtain ⟨b, i, r, x, y, n, b', k, e, v⟩ := (uk ▸ h₀ : Handed' S.key _ S.v U.v c₀).handover home hr
    obtain ⟨z, ez⟩ := sf
    exact ⟨z ++ b, i, r, x, y, n, b', k, by rw [← ez, e, List.append_assoc], v⟩
  have hj : j₁ ∈ new := by decide
  have lv (j) : lev 20 ∅ j ≤ 20 := by rw [lev]; split_ifs; exacts [(lvl_out (notMem_empty j)).le, by omega]
  have quiet {i run} {x : Command (types Tri Unit) ⊕ Order Tri} {y n} (v : (.step i run x y n : Event (layered W)) ∈ (seen c).events) : x = .inr (.copy 0 0) := (h.marks _ _ _ _ _ v).1.elim id fun u => by have := lv i; omega
  have dk := h.desk j₁ hj; rw [lev, if_pos hj, lvl_out (notMem_empty _)] at dk
  obtain ⟨u₁, w₁, e₁', cl₁⟩ := st c j₁ _ _ h.clear (.approve (.sign (filing U.key)) fun t ⟨o, n, m⟩ => by
    cases quiet (List.mem_map.2 ⟨_, List.mem_map.2 ⟨_, m, rfl⟩, rfl⟩))
  rw [told_cons, told_cons]
  dsimp only [x₁, x₂]
  rw [e₁']
  obtain ⟨u₂, w₂, e₂', cl₂⟩ := st _ j₁ _ _ cl₁ (.file (reported U.key))
  rw [e₂']
  have fs := file_step bt hj (q j₁).1 (q j₁).2 dk
  have ed : (eval (a j₁) ((c.state j₁).1.1.2.step j₁ W (.inl (.sign (filing U.key))))) = ({}, { (c.state j₁).1.1.2 with armed := [filing U.key] }) := by
    show (_, ({ (c.state j₁).1.1.2 with armed := _ :: (c.state j₁).1.1.2.armed } : Desk Tri)) = _
    rw [dk.armed]; rfl
  simp only [ed, update_self] at cl₂ ⊢
  dsimp only at fs
  generalize eval (a j₁) (Desk.step j₁ W _ (Sum.inr (Order.feed 2 _))) = z at fs cl₂ ⊢
  obtain ⟨mk, tr, w, wd⟩ := fs
  let L : Log (layered W) := ((seen c).add (.step j₁ 0 (.inl (.sign (filing U.key))) {} [])).add (.step j₁ 0 (.inr (.copy 0 0)) z.1 [])
  show Handover L _ _ _ ∧ Budget L ∧ Capped L ∧ _
  have marks {i run} {x : Command (types Tri Unit) ⊕ Order Tri} {y : Said Tri} {n} (v : (.step i run x y n : Event (layered W)) ∈ L.events) :
      (x = .inr (.copy 0 0) ∨ x = .inl (.sign (filing U.key))) ∧ ∀ t ∈ y.mark, t.1 = tK ∧ t.2.1 = 0 ∨ t.1 = tH S.key ∧ t.2.1 = one ∨ t.1 = tB U.key ∧ t.2.1 = two := by
    rcases List.mem_cons.1 v with v | v
    · cases v; exact ⟨.inl rfl, fun t m => by rw [mk] at m; cases m; exact .inr (.inr ⟨rfl, rfl⟩)⟩
    rcases List.mem_cons.1 v with v | v
    · cases v; exact ⟨.inr rfl, nofun⟩
    · exact ⟨.inl (quiet v), (h.marks _ _ _ _ _ v).2⟩
  have ran {t rid} (v : Ran L t rid) :
      t = tK ∧ rid = 0 ∨ t = tH S.key ∧ rid = one ∨ t = tB U.key ∧ rid = two := let ⟨_, _, _, _, _, _, m, e⟩ := v; (marks m).2 _ e
  have good (j : Sit) (n : j ≠ j₁) (r) : ¬ L.Corrupt j ∧
      (ages L j r).Nodup := by
    refine ⟨fun u => ?_, ?_⟩
    · obtain ⟨e, u, w⟩ := List.mem_map.1 (show Event.corrupt j ∈ (seen c).events by simpa [L, Log.Corrupt, Log.add] using u)
      obtain ⟨e', u', rfl⟩ := List.mem_map.1 u
      cases e' with
      | step => cases w
      | corrupt => cases w; exact h.clear.clean _ u'
    · rw [ages_add _ _ _ _ _ _ (k := some 19) mk, ages_add _ _ _ _ _ _ (t := tK) (rid := 0) (k := none) rfl, if_neg fun u => n u.1.symm, if_neg fun u => n u.1.symm]
      exact (h.line j).1 r
  have one' (P : Dig → Prop) (x) (h : ∀ y, P y → y = x) : {y | P y}.ncard ≤ 1 := (Set.ncard_le_ncard (t := {x}) h).trans (Set.ncard_singleton x).le
  refine ⟨let ⟨b, i, r, x, y, n, b', k, e, v⟩ := hand; ⟨_ :: _ :: b, i, r, x, y, n, b', k, congrArg (fun l => _ :: _ :: l) e, v⟩, fun t rid v => ?_,
    ⟨⟨one' _ 0 fun y ⟨_, v⟩ => (ran v).elim (·.2) (·.elim (nomatch ·.1) (nomatch ·.1)), one' _ one fun y ⟨_, _, _, v⟩ => (ran v).elim (nomatch ·.1) (·.elim (·.2) (nomatch ·.1))⟩,
      fun _ _ _ _ _ _ v => (marks v).1.elim nofun nofun, trusted_add (trusted_add (y := {}) h.trusted _ _ fun _ m => nomatch m) _ _ fun t m => by rw [tr] at m; cases m⟩,
    fun ⟨i, _, x, u, y, v, _, w⟩ => w ((cl₂.made i x u).trans (cl₂.made i y v).symm), fun ⟨i, _, x, u, y, v, q, w⟩ => w ((cl₂.tops i x u).trans (q ▸ (cl₂.tops i y v).symm)),
    j₁, filing U.key, 2, 0, _, _, z.1, two, 19, w, rfl, ⟨_, _, .tail _ (.head _)⟩, .head _, wd, by rw [mk, code_one, ← uk]⟩
  rcases ran v with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  exacts [⟨j₀, mem_union_left _ (show j₀ ∈ Tri.members 0 by decide), good _ (by decide) _⟩, ⟨j₀, mem_union_left _ (show j₀ ∈ Tri.members 0 by decide), good _ (by decide) _⟩,
    ⟨⟨4, by decide⟩, show (⟨4, by decide⟩ : Sit) ∈ new by decide, good _ (by decide) _⟩]
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Making.Seen
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
theorem file_opens : FileOpens := Seen.file_of Seen.keyPart Seen.batchPart Seen.phasePart
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Making

import MoulinMajority.Sealed.OnBytes.ChosenMoves.Witness.LastRun
/-! # A file that is false by its bytes, and one step astray -/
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
def Shelved (c : Board) : Prop := ∀ i run x y n, .step i run x y n ∈ c.log.events → ∀ k ∈ y.stored, (y.name, k, y.about) ∈ (c.state i).2.2
theorem shelved_step (i run x) (c : Board) (h : Shelved c) : Leaves (fun r => Shelved r.2) (rule.answer (.step i run x) c) := by
  rw [Model.answer]; split_ifs
  swap; · exact h
  refine Common.Hop.Rule.leaves_bind (Common.Hop.Rule.leaves_true _) fun u _ => Common.Hop.Rule.leaves_bind (leaves_first (P := fun y => y.2.2.2 = (c.state i).2.2.after y.1.1) _ ?_ _) fun ⟨⟨y, s⟩, sh⟩ t j r x' y' n m k hk => ?_
  · exact leaves_via (Common.Hop.Rule.leaves_bind (Common.Hop.Rule.leaves_true _) fun _ _ => Common.Hop.Rule.leaves_bind (Common.Hop.Rule.leaves_true _) fun _ _ => by exact rfl) _
  · have t' : s.2.2 = (c.state i).2.2 ++ (y.1.stored.map (y.1.name, ·, y.1.about)).toList := t
    rcases List.mem_cons.1 m with e | m'
    · cases e; simp only [update_self]; rw [t']; exact List.mem_append_right _ (Option.mem_toList.2 (Option.map_eq_some_iff.2 ⟨_, hk, rfl⟩))
    · by_cases e : j = i
      · subst e; simp only [update_self]; rw [t']; exact List.mem_append_left _ (h _ _ _ _ _ m' k hk)
      · dsimp only; rw [@update_of_ne _ _ (_) _ _ e]; exact h _ _ _ _ _ m' k hk
theorem shelved_after (o : Answers) (l : List (Sit × Bid)) : ∀ c, Shelved c → Shelved (after o l c) := by
  induction l with
  | nil => exact fun _ => id
  | cons x l ih => exact fun c h => by rw [after_cons]; exact ih _ (leaves_at (shelved_step x.1 0 (.inr x.2) c h) _ (eval_mem o _))
theorem falseBytes_of (keyPart : KeyPart) (batchPart : BatchPart) (phasePart : PhasePart) : FalseBytes := by
  obtain ⟨S, S', ok, ok', t₁, t₂, home, g₂, T₂, k₂, s₁, s₂, fine, t0, α, α', α0, α0', li, li'⟩ := keyPart formPart
  obtain ⟨U₀, e₁, e₂, b₀, f₀⟩ := batchPart S'.key S'.v α' (by rw [k₂]) li'
  obtain ⟨BW, qW, σ, ph⟩ := phasePart U₀ α' b₀ f₀ (by rw [e₁, k₂]; exact t0) α0' (e₂ ▸ li')
  let U : Sequel := { U₀ with BW := BW, qW := qW, σ := σ }
  have bt : U.Batch := ⟨b₀.home, b₀.plain, b₀.first, b₀.done, b₀.early, b₀.enter, b₀.late, b₀.ready, b₀.echo⟩
  have uk : U.key = { S.key with runNo := 1, committee := 1 } := e₁.trans k₂
  obtain ⟨l₀, h₀⟩ := handedV ok ok' t₁ t₂ home g₂ T₂ k₂ s₁ s₂
  obtain ⟨f, s, -, tb⟩ := tableNext S.T U.T U.key (t₁ ▸ ok.ok.plain) bt.plain
  obtain ⟨a, q, mem, st⟩ := tb 0
  obtain ⟨eV, hr, h₀, dk, -⟩ := h₀ _ a (fun c i b x cl g => st c i _ _ cl (.old _ _ g)) fun j => fine ▸ (q j).1
  rw [← e₁, ← e₂] at h₀
  let j₀ : Sit := ⟨0, by decide⟩; let j₁ : Sit := ⟨3, by decide⟩
  have sz : RealKem.Sized kem := fun _ _ => (List.length_append ..).trans (by rw [List.length_ofFn, List.length_replicate])
  have one' (P : Dig → Prop) (x) (h : ∀ y, P y → y = x) : {y | P y}.ncard ≤ 1 := (Set.ncard_le_ncard (t := {x}) h).trans (Set.ncard_singleton x).le
  have fine' (c₀ : Board) (h₀ : Handed' S.key U.key S.v U.v c₀) (L : Log (layered W)) (ran : ∀ {t rid}, Ran L t rid → t = tK ∧ rid = 0 ∨ t = tH S.key ∧ rid = one)
      (good : ∀ r, ¬ L.Corrupt j₀ ∧ (ages L j₀ r).Nodup) : Budget L ∧ Caps L :=
    ⟨fun t rid v => by rcases ran v with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact ⟨j₀, mem_union_left _ (show j₀ ∈ Tri.members 0 by decide), good _⟩,
      one' _ 0 fun y ⟨_, v⟩ => (ran v).elim (·.2) (nomatch ·.1), one' _ one fun y ⟨_, _, _, v⟩ => (ran v).elim (nomatch ·.1) (·.2)⟩
  have clean (c₀ : Board) (h : Clear c₀) (j) (u : Event.corrupt j ∈ (seen c₀).events) : False := by
    obtain ⟨e, u, w⟩ := List.mem_map.1 u
    obtain ⟨e', u', rfl⟩ := List.mem_map.1 u
    cases e' with
    | step => cases w
    | corrupt => cases w; exact h.clean _ u'
  let o := tableWith fineTable f s 0
  let junk : Bytes := encode [List.ofFn (o (.inr (.inl (hashIn "cohort" [[]]))) : Dig), zeros 64, List.ofFn U.key.rho, MoulinMajority.pack [(true, 1536)] (ofQ (nth U.key.t)), text "moulin-m-1", []]
  have short : junk.length < 2 ^ 64 := lt_of_le_of_lt (encode_le (n := 4416) (by norm_num) (by
      simp only [List.forall_mem_cons]; exact ⟨List.length_ofFn.trans_le (by norm_num), by simp [zeros], by simp, by rw [MoulinMajority.Byte.pack_length]; decide, by decide, by simp, nofun⟩)) (by simp)
  have back : cohortIn junk = List.ofFn (o (.inr (.inl (hashIn "cohort" [[]]))) : Dig) := by
    rw [cohortIn, MoulinMajority.Byte.decode_encode _ (short.trans (Nat.pow_lt_pow_right (by norm_num) (by norm_num)))]; rfl
  refine ⟨Tri, site, kem, o, l₀.map (fun x => (x.1, .inr x.2)), ⟨U.key, [], junk, [], junk, o (.inr (.inl (hashIn "holds" [junk]))), U.σ⟩, MoulinMajority.Witness.trio_ok 2, fun _ => (by decide : 0 < 3), sz, even_codes.1, even_codes.2,
    MoulinMajority.ByteMove.Wit.plain_fail, _, memV _ _, by rw [show eval o (Prog.serve ruleV.answer _ start) = _ from Prod.ext (Subsingleton.elim ..) (eV.trans (told_bids ..).symm)]; exact mem _, ?_⟩
  rw [show (eval o ((telling kem (l₀.map fun x => (x.1, .inr x.2))).serve ruleV.answer start)).2 = after o l₀ start from eV]
  have inv : Shelved (after o l₀ start) := shelved_after o l₀ start fun _ _ _ _ _ m => nomatch m
  generalize after o l₀ start = c₀ at h₀ inv ⊢
  obtain ⟨bu, ca⟩ := fine' c₀ h₀ (seen c₀) (fun ⟨_, _, _, _, _, _, m, e⟩ => (h₀.marks _ _ _ _ _ m).2 _ e) fun r => ⟨clean c₀ h₀.clear _, h₀.line _ r⟩
  have no : ¬ Reports c₀ [] junk := fun ⟨i, _, _, y, _, m, ab, key, k, _⟩ => by
    have := inv _ _ _ _ _ m key k
    rw [h₀.clear.kept i, keptOf, ab] at this
    obtain ⟨z, -, e⟩ := List.mem_map.1 this
    have e : roster (Tri.committee i) = [] := (Prod.mk.inj (Prod.mk.inj e).2).2
    have le : Tri.committee i ≤ 1 := (by decide : ∀ j : Sit, Tri.committee j ≤ 1) i
    have := (lists_roster le).2.1
    rw [e] at this; simp at this; omega
  have yes : ∃ about, Reports c₀ about junk := by
    obtain ⟨i, r, x, y, n, u, v, w⟩ := h₀.moved
    obtain ⟨e, u, w'⟩ := List.mem_map.1 u
    obtain ⟨e', u', rfl⟩ := List.mem_map.1 u
    cases e' with
    | corrupt => cases w'
    | step => cases w'; exact ⟨_, _, _, _, _, _, u', rfl, U.key, v, _, _, _, by rw [w]⟩
  have win (cap : Log (layered W) → Prop) (h : cap (seen c₀)) : fixed o (falseFile Reports cap ⟨U.key, [], junk, [], junk, o (.inr (.inl (hashIn "holds" [junk]))), U.σ⟩ c₀) = .pure True := by
    unfold falseFile fn
    refine (fixed_first o _ _).trans ((fixed_first o _ _).trans ((fixed_first o _ _).trans ((fixed_first o _ _).trans ?_)))
    show fixed o (Prog.via _ (Prog.via _ _ : Prog _ _ Prop) >>= _) = _
    rw [Hop.fixed_bind, Common.via_via, fixed_through _ fineTable _ fun _ => rfl]
    erw [ph.valid]
    rw [PMF.pure_bind]
    obtain ⟨i, r, x, y, n, u, v, -⟩ := h₀.moved
    refine congrArg PMF.pure (eq_true ⟨trivial, ⟨rfl, back⟩, ⟨by simp, by simp only [List.forall_mem_cons]; exact ⟨short, short, by simp, by simp, nofun⟩⟩, ⟨i, r, x, y, n, u, v⟩,
      no, fun ⟨k, P, _, _, _, _, a, b, v⟩ => ?_, bu, h⟩)
    obtain ⟨j, u⟩ := card_pos.1 (lt_of_lt_of_le (by decide : 0 < 3) b)
    obtain ⟨_, -, _, _, _, m⟩ := v j (mem_sdiff.2 ⟨u, notMem_empty _⟩)
    cases (h₀.marks _ _ _ _ _ m).1
  refine ⟨yes, ?_⟩
  exact List.forall_mem_cons.2 ⟨win _ ⟨ca, fun _ _ _ _ _ _ v => (by cases (h₀.marks _ _ _ _ _ v).1), h₀.trusted⟩, List.forall_mem_cons.2 ⟨win _ ca, nofun⟩⟩
theorem falseBytes : FalseBytes := falseBytes_of keyPart batchPart phasePart
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Making.Seen
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Making.Filed
open Classical Finset Function Common Common.Threshold Common.Hop
open Shared.Games Moulin.Proof
variable {G : Setup} {K : MoulinMajority.Kem}
open Vetted (plainModel)
theorem one_step {s : Notes} {c : Config (onBytes K G)} (h : ∀ z, z ∈ s.seen ↔ Noted c.log.events z) (i : Party G) (hi : ¬ c.log.Corrupt i) (run p task period seed key old new) (f : Filing) (hf : f.about = old)
    (hz : Holds f.report (((decodeParts task).getD []).getD 5 []) key) (no : ¬ ∃ z ∈ s.seen, Shows old f.report z) :
    Leaves (fun r => Astray r.2.log) ((starting (K := K) false i run (fun k => .open p task period seed (some k) old new) (((decodeParts task).getD []).getD 5 [], key, old) f s).serve (plainModel K G).answer c) := by
  have nz : (((decodeParts task).getD []).getD 5 [], key, old) ∉ s.seen := fun m => no ⟨_, m, rfl, hz⟩
  have nf : s.seen.find? (Shows f.about f.report ·) = none := List.find?_eq_none.2 fun z m u => no ⟨z, m, hf ▸ of_decide_eq_true u⟩
  unfold starting
  rw [if_neg nz, nf]
  simp only [Bool.false_eq_true, if_false]
  have st : Leaves (fun r => ∃ y n, r.2.log.events = .step i run (.inr (.open p task period seed (some key) old new)) y n :: c.log.events)
      ((plainModel K G).answer (.step i run (.inr (.open p task period seed (some key) old new))) c) := by
    rw [Model.answer, if_pos ⟨hi, trivial, nofun⟩]
    exact Rule.leaves_bind (Rule.leaves_true _) fun _ _ => Rule.leaves_bind (Rule.leaves_true _) fun ⟨⟨_, _⟩, _⟩ _ => ⟨_, _, rfl⟩
  exact Rule.leaves_bind st fun r ⟨y, n, e⟩ => ⟨[], i, run, p, task, period, seed, key, old, new, y, n, _, e, fun u => nz ((h _).2 u)⟩
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Making.Filed
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
theorem false_by_bytes : FalseBytes := Seen.falseBytes
theorem misleads : Misleads := fun _ _ _ _ _ i run p task period seed key old new f h hi hf hz no r m => leaves_at (Filed.one_step h i hi run p task period seed key old new f hf hz no) r m
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Making

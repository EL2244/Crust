import MoulinMajority.Sealed.OnBytes.ChosenMoves.Witness.FileRun
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Witness.StoresTop
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Witness.LastStatement
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Filed.CallerProof
/-! # The paths for the last reply and for a false file -/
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

theorem last_step {S : Sc} {v key} (ok : Plot S v) (ht : S.t = tH key) {j : Sit} (hj : j ∈ new) {a : (x : Wish Tri) → x.Ans} {T} (q : Quiet S.g T j a) {N} {d : Desk Tri} (h : Desked S v 1 N 7 j d) :
    let y := eval a (d.step j W (.inr (.feed 1 (.reply (replyTo S.t (S.B 6) 6 j)))))
    y.1.word = .octets [1] ∧ y.1.mark = some (S.t, ridAt S.t, 6) ∧ y.1.trusts = none := by
  obtain ⟨x, hx, h₁, h₂, h₃, h₄, h₅, h₆, h₇, -, h₉⟩ := h.seat 6 rfl
  have mr : j ∈ S.t.receivers := ht ▸ hj
  have ms : j ∈ seats S.t := by rw [ht, show seats (tH key) = univ from all_seats _]; exact mem_univ _
  have form := formPart _ ok.kind
  obtain ⟨len, hd, hr, pr⟩ := h₉ (by decide)
  obtain ⟨bt, wt, le, f₁, f₂, f₃⟩ := hd.shows
  have dp : x.proc.depth = 6 := by simp only [Proc.depth, bt, if_true, len]
  obtain ⟨list, own, rd, l₀⟩ := form.later x (S.B 6) 6 j ms h₁ hr dp (by decide) (by rw [ht]; exact (by decide : 6 < 7)) le
  obtain ⟨fit, -⟩ := form.fits (S.B 6) 6
  have pa : MoulinMajority.Linking.passAt S.t = 3 := by rw [ht]; rfl
  rw [Holds, if_neg (by omega), pa] at hd
  obtain ⟨b, s, k, live, -, ph, fl, e, -, fo⟩ := hd
  obtain ⟨z, ez⟩ := ok.ends key ht j mr
  cases e.symm.trans ez
  rw [pa] at fl
  have hear' := eval_hear (fun u => eval a (x.needs j W 0 u)) S.t true b (r := gotAt S.t (S.B 6) 6) (handed := handOf S.t (F S.t 6) (S.B 6) j) (tags := 0) fl.wait fl.head _ rfl nofun fun i u => by
    rw [fl.party] at u
    obtain ⟨y, y₁, y₂, y₃⟩ := echo_of (n := 6) ok.ok.slots (by have := fo.1; unfold MoulinMajority.Linking.Fields at this; rwa [fl.len] at this) (mem_of_mem_erase u)
    obtain ⟨hi, w, sv, v₁, v₂⟩ := form.said (faceOf x.proc.memory 0) (S.B 6) i y j ms f₁ (by rw [f₂, ht]; exact (by decide : 6 < 7)) f₃ (ne_of_mem_erase u) (f₂ ▸ y₁) y₂
    rw [f₂, ← fit.2.1] at sv
    cases y <;> first | cases y₃ | skip
    all_goals exact (congrArg (fun e => a (.old x.ring (.check i 0 e 0))) sv).trans (q.check _ _ _ _ (pr i hi) v₁ v₂)
  have tk : eval a (x.take j W [] (eval a (x.reads j W (.reply (replyTo S.t (S.B 6) 6 j))))) = some (.octets [1], { x with proc.live := false }, none) := by
    rw [rd, eval_pure]
    unfold Seat.take; dsimp only
    rw [if_neg (by rw [h₁, ht]; exact Bool.false_ne_true), if_pos ⟨h₂ (.inr mr), wt _ rfl⟩, Seat.reply, eval_bind, eval_old, q.part, if_neg (not_not.2 l₀)]
    dsimp only
    rw [if_neg (by omega), h₃]
    simp only [show ¬ 6 ≤ 1 by decide, if_false, Option.elim_some]
    rw [eval_bind, eval_old, q.due, if_neg (by simp), eval_bind, eval_old, q.view, if_neg fun u => by rw [h₁, ht] at u; exact Bool.false_ne_true u.1]
    simp only [pure_bind, eval_bind, eval_via, replied, ph, h₁]
    erw [hear']
    simp only [onward, asking, eval_bind, eval_via, eval_pure, send, Seat.ends, confirmed, update_self, h₁, h₃]
    rfl
  simp only [Desk.step, Desk.give, Option.mem_def.1 hx, Option.elim, eval_bind, h.armed, tk, eval_pure]
  exact ⟨rfl, (if_neg (show ¬ x.proc.depth = 0 by omega)).trans (by rw [h₁, h₄, hr]), trivial⟩
theorem fixed_first (o : (z : Octet Tri) → Octet.Ans Tri z) {β} (z) (k : Octet.Ans Tri z → Octets Tri β) : fixed o ((.ask z .ret : Octets Tri _) >>= k) = fixed o (k (o z)) := rfl
theorem last_of' (keyPart : KeyPart) (batchPart : BatchPart) (phasePart : PhasePart) : Confirms ∧ FalseFiled := by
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
  constructor
  · let x₁ : Command (types Tri Unit) ⊕ Bid := .inr (.feed 1 (.reply (replyTo S'.t (S'.B 6) 6 j₁)))
    refine ⟨Tri, site, kem, tableWith fineTable f s 0, l₀.map (fun x => (x.1, .inr x.2)) ++ [(j₁, x₁)], S.key, 1, one, MoulinMajority.Witness.trio_ok 2, sz, even_codes.1, even_codes.2,
      MoulinMajority.ByteMove.Wit.plain_fail, by rw [home]; decide, _, memV _ _, ?_⟩
    rw [show (eval (tableWith fineTable f s 0) ((telling kem (l₀.map (fun x => (x.1, .inr x.2)) ++ [(j₁, x₁)])).serve ruleV.answer start)).2 =
        told (tableWith fineTable f s 0) [(j₁, x₁)] (after (tableWith fineTable f s 0) l₀ start) from (toldV_append ..).trans (by
      rw [eV]; exact same_of _ _ _ fun x u z v => by rw [List.mem_singleton.1 u] at v; cases v), told_cons]
    generalize after (tableWith fineTable f s 0) l₀ start = c₀ at h₀ hr dk ⊢
    have hand := (uk ▸ h₀ : Handed' S.key _ S.v U.v c₀).handover home hr
    obtain ⟨N, dk⟩ := dk j₁ (by decide)
    obtain ⟨u, w, e, cl⟩ := st c₀ j₁ _ _ h₀.clear (.old _ _ (.feed 1 (replyTo S'.t (S'.B 6) 6 j₁)))
    have ls := last_step ok' t₂ (by decide : j₁ ∈ new) (g₂ ▸ fine ▸ (q j₁).1) dk
    dsimp only [x₁] at ls ⊢
    rw [e]
    generalize eval (a j₁) (Desk.step j₁ W _ (Sum.inr (Order.feed 1 _))) = z at ls cl ⊢
    obtain ⟨wd, mk, tr⟩ := ls
    rw [t₂] at mk
    let L : Log (layered W) := (seen c₀).add (.step j₁ 0 (.inr (.copy 0 0)) z.1 [])
    show Handover L _ _ _ ∧ Budget L ∧ Capped L ∧ _
    obtain ⟨bu, ca⟩ := fine' c₀ h₀ L (fun ⟨_, _, _, _, _, _, m, e⟩ => by
        rcases List.mem_cons.1 m with v | v
        · cases v; rw [mk] at e; cases e; exact .inr ⟨rfl, rfl⟩
        · exact (h₀.marks _ _ _ _ _ v).2 _ e)
      fun r => ⟨fun u => clean c₀ h₀.clear _ (by simpa [L, Log.Corrupt, Log.add] using u), by rw [ages_add _ _ _ _ _ _ (k := some 6) mk, if_neg fun u => absurd u.1 (by decide)]; exact h₀.line _ r⟩
    exact ⟨let ⟨b, i, r, x, y, n, b', k, e, v⟩ := hand; ⟨_ :: b, i, r, x, y, n, b', k, congrArg (_ :: ·) e, v⟩, bu,
      ⟨ca, fun _ _ _ _ _ _ v => (List.mem_cons.1 v).elim (fun u => by cases u) (fun v => by cases (h₀.marks _ _ _ _ _ v).1), trusted_add h₀.trusted _ _ fun t m => by rw [tr] at m; cases m⟩,
      fun ⟨i, _, x, u, y, v, _, w⟩ => w ((cl.made i x u).trans (cl.made i y v).symm), fun ⟨i, _, x, u, y, v, e, w⟩ => w ((cl.tops i x u).trans ((congrArg topOf e).trans (cl.tops i y v).symm)),
      j₁, by decide, 1, _, z.1, 6, .head _, wd, by rw [mk, home]; rfl⟩
  · let o := tableWith fineTable f s 0
    let junk : Bytes := encode [List.ofFn (o (.inr (.inl (hashIn "cohort" [[]]))) : Dig)]
    have short : junk.length < 2 ^ 64 := lt_of_le_of_lt (encode_le (n := 64) (by norm_num) (List.forall_mem_singleton.2 List.length_ofFn.le)) (by simp)
    have back : decodeParts junk = some [List.ofFn (o (.inr (.inl (hashIn "cohort" [[]]))) : Dig)] := MoulinMajority.Byte.decode_encode _ (short.trans (Nat.pow_lt_pow_right (by norm_num) (by norm_num)))
    refine ⟨Tri, site, kem, o, l₀.map (fun x => (x.1, .inr x.2)), ⟨U.key, [], junk, [], junk, o (.inr (.inl (hashIn "holds" [junk]))), U.σ⟩, MoulinMajority.Witness.trio_ok 2, fun _ => (by decide : 0 < 3), sz, even_codes.1, even_codes.2,
      MoulinMajority.ByteMove.Wit.plain_fail, _, memV _ _, by rw [show eval o (Prog.serve ruleV.answer _ start) = _ from Prod.ext (Subsingleton.elim ..) (eV.trans (told_bids ..).symm)]; exact mem _, ?_⟩
    rw [show (eval o ((telling kem (l₀.map fun x => (x.1, .inr x.2))).serve ruleV.answer start)).2 = after o l₀ start from eV]
    generalize after o l₀ start = c₀ at h₀ ⊢
    obtain ⟨bu, ca⟩ := fine' c₀ h₀ (seen c₀) (fun ⟨_, _, _, _, _, _, m, e⟩ => (h₀.marks _ _ _ _ _ m).2 _ e) fun r => ⟨clean c₀ h₀.clear _, h₀.line _ r⟩
    have no (y) : ¬ Reports c₀ y junk := fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, e⟩ => by
      have := congrArg List.length (MoulinMajority.Byte.encode_inj _ _ (short.trans (Nat.pow_lt_pow_right (by norm_num) (by norm_num))) e)
      simp at this
    have win (cap : Log (layered W) → Prop) (h : cap (seen c₀)) : fixed o (falseFile Reports cap ⟨U.key, [], junk, [], junk, o (.inr (.inl (hashIn "holds" [junk]))), U.σ⟩ c₀) = .pure True := by
      unfold falseFile fn
      refine (fixed_first o _ _).trans ((fixed_first o _ _).trans ((fixed_first o _ _).trans ((fixed_first o _ _).trans ?_)))
      show fixed o (Prog.via _ (Prog.via _ _ : Prog _ _ Prop) >>= _) = _
      rw [Hop.fixed_bind, Common.via_via, fixed_through _ fineTable _ fun _ => rfl]
      erw [ph.valid]
      rw [PMF.pure_bind]
      obtain ⟨i, r, x, y, n, u, v, -⟩ := h₀.moved
      refine congrArg PMF.pure (eq_true ⟨trivial, ⟨rfl, by rw [cohortIn, back]; rfl⟩, ⟨by simp, by simp only [List.forall_mem_cons]; exact ⟨short, short, by simp, by simp, nofun⟩⟩, ⟨i, r, x, y, n, u, v⟩,
        no _, fun ⟨k, P, _, _, _, _, a, b, v⟩ => ?_, bu, h⟩)
      obtain ⟨j, u⟩ := card_pos.1 (lt_of_lt_of_le (by decide : 0 < 3) b)
      obtain ⟨_, -, _, _, _, m⟩ := v j (mem_sdiff.2 ⟨u, notMem_empty _⟩)
      cases (h₀.marks _ _ _ _ _ m).1
    refine ⟨no, ?_⟩
    exact List.forall_mem_cons.2 ⟨win _ ⟨ca, fun _ _ _ _ _ _ v => (by cases (h₀.marks _ _ _ _ _ v).1), h₀.trusted⟩, List.forall_mem_cons.2 ⟨win _ ca, nofun⟩⟩
theorem strays : Strays := by
  obtain ⟨S, S', ok, ok', t₁, t₂, home, g₂, T₂, k₂, s₁, s₂⟩ := plots formPart
  obtain ⟨f, tb⟩ := tablePart S.g S.T (t₁ ▸ ok.ok.plain)
  obtain ⟨a, q, mem, st⟩ := tb 0
  let j₁ : Sit := ⟨3, by decide⟩
  let b : Bid := .open 1 (encode (partsOf (tH S.key))) 0 0 (some S.key) (roster 0) (roster 1)
  obtain ⟨u, w, e, -⟩ := st start j₁ b _ ⟨fun _ h => (nomatch h), fun _ => rfl, fun _ => rfl, fun _ _ h => (nomatch h), fun _ _ h => (nomatch h), fun _ _ _ h => (nomatch h), fun _ => rfl⟩ (.join S.key (by decide) home)
  obtain ⟨dk, mk, -⟩ := Desked.opens (p := 1) (N := []) (d := {}) (κ := ⟨fun _ => none, Tri.members 1⟩) ok' (formPart _ ok'.kind) (g₂ ▸ q j₁) (by rw [t₂, show seats (tH S.key) = univ from all_seats _]; exact mem_univ _)
    ⟨rfl, fun _ _ => rfl, nofun, ⟨fun _ => none, ∅⟩, rfl⟩ (by
      rw [t₂, Desk.holds, (formPart _ (t₂ ▸ ok'.kind)).shape]
      exact (if_pos rfl).trans ((if_neg (by decide : j₁ ∉ Tri.members 0)).trans (by rw [if_neg (by decide : j₁ ∉ Tri.members 0)]; rfl))) (by rw [t₂]; rfl) (2 ^ 64 * 3 + 2 ^ 72, 0)
  rw [t₂] at dk mk
  refine ⟨Tri, kem, tableAt S.g f 0, (j₁, b), MoulinMajority.Witness.trio_ok 2, fun _ _ => (List.length_append ..).trans (by rw [List.length_ofFn, List.length_replicate]), even_codes.1,
    MoulinMajority.ByteMove.Wit.plain_fail, _, mem _, ?_⟩
  rw [show (eval (tableAt S.g f 0) ((sending kem [(j₁, b)]).serve rule.answer start)).2 = (eval (tableAt S.g f 0) (rule.answer (.step j₁ 0 (.inr b)) start)).2 from after_cons _ (j₁, b) [] start, e]
  have no' {t rid} {z : Said Tri} (mk : z.mark = none) (v : Ran (W := W) (Log.add ⟨([], ()), []⟩ (.step j₁ 0 (.inr (.copy 0 0)) z [])) t rid) : False := by
    obtain ⟨_, _, _, _, _, _, m, v⟩ := v
    cases List.mem_singleton.1 m
    exact nomatch mk.symm.trans v
  have no {t rid} := @no' t rid _ mk
  have none' (P : Dig → Prop) (n : ℕ) (h : ∀ y, ¬ P y) : {y | P y}.ncard ≤ n := (Set.ncard_le_ncard (t := ∅) h).trans (by simp)
  refine ⟨⟨[], _, _, _, _, _, _, _, _, _, _, _, [], rfl, fun ⟨_, _, _, _, _, m, _⟩ => nomatch m⟩, fun _ _ v => (no v).elim,
    ⟨none' _ _ fun _ ⟨_, v⟩ => no v, none' _ _ fun _ ⟨_, _, _, v⟩ => no v⟩, 1, ?_⟩
  obtain ⟨x, hx, -⟩ := dk.seat 0 rfl
  simp only [RealKem.plain, asRead, update_self]
  exact Option.isSome_of_mem hx
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Making.Seen
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
theorem confirms : Confirms := (Seen.last_of' Seen.keyPart Seen.batchPart Seen.phasePart).1
theorem false_filed : FalseFiled := (Seen.last_of' Seen.keyPart Seen.batchPart Seen.phasePart).2
theorem strays : Strays := Seen.strays
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Making

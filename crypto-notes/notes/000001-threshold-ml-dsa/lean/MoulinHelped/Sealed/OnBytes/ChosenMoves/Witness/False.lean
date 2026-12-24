import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.StoresTop
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.Signing.Top
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.FalseStatement
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Filed.CallerProof
/-! # A false file, a start on none, and one step astray -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Seen
open Classical Finset Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinHelped.Sessions (types Mac Memory Need Out Batch Phase hear send)
open MoulinHelped.ByteMove.Hand (Tri Sit tK tH Kind zeros commonOf privateOf listOf handOf sumOf Plain keyTask handTask)
open MoulinHelped.Linking (passAt)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open MoulinHelped.ByteMove.Hand (Sc lvl lvl_out)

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
  refine ⟨Tri, kem, tableAt S.g f 0, (j₁, b), MoulinHelped.Witness.trio_ok 2, fun _ _ => (List.length_append ..).trans (by rw [List.length_ofFn, List.length_replicate]), even_codes.1,
    MoulinHelped.ByteMove.Wit.plain_fail, _, mem _, ?_⟩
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
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Seen
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Filed
open Classical Finset Function Common Common.Threshold Common.Hop
open Shared.Games Moulin.Proof
variable {G : Setup} {K : MoulinHelped.Kem}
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
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Filed
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Signing
open Classical Finset Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof
open MoulinHelped.ByteMove.Two (Tri Sit trio_ok)
open MoulinHelped.Sealed.OnBytes.Keys.Making.Seen
theorem parts_le {n : ℕ} (hn : n < 2 ^ 20) {parts : List Bytes} (v : ∀ p ∈ parts, p.length ≤ n) : (encode parts).length ≤ parts.length * (257 + n) := by
  induction parts with
  | nil => simp [MoulinHelped.Byte.encode_nil]
  | cons a p ih =>
    have a1 := v a List.mem_cons_self; have a2 := ih fun _ m => v _ (List.mem_cons_of_mem _ m)
    have a3 := MoulinHelped.Byte.lenBytes_lt (L := a.length) ((a1.trans_lt hn).trans (Nat.pow_lt_pow_right (by norm_num) (by norm_num)))
    rw [MoulinHelped.Byte.encode_cons]; simp only [List.length_append, List.length_cons, List.length_reverse, MoulinHelped.Byte.le_length, Nat.add_mul]; omega
theorem sending_eq {G : Setup} (K : MoulinHelped.Kem) (l : List (Party G × Bid)) : Making.sending K l = sending K l := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [Making.sending, sending, ih]
theorem serve_same {G : Setup} {K : MoulinHelped.Kem} (l : List (Party G × Bid)) (h : ∀ x ∈ l, joining (G := G) (.inr x.2) = none) (c) :
    (sending K l).serve (vetting K G).answer c = (sending K l).serve (Vetted.plainModel K G).answer c := by
  induction l generalizing c with
  | nil => rfl
  | cons x l ih =>
    show (vetting K G).answer (.step x.1 0 (.inr x.2)) c >>= _ = (Vetted.plainModel K G).answer (.step x.1 0 (.inr x.2)) c >>= _
    rw [Vetted.passes_on c _ _ _ fun z v => by rw [h x (.head _)] at v; cases v]
    exact congrArg _ (funext fun r => ih (fun y m => h y (.tail _ m)) r.2)
theorem fixed_first (o : (z : Octet Tri) → Octet.Ans Tri z) {β} (z) (k : Octet.Ans Tri z → Octets Tri β) : fixed o ((.ask z .ret : Octets Tri _) >>= k) = fixed o (k (o z)) := rfl
set_option exponentiation.threshold 2100 in
theorem falseFiled : FalseFiled := by
  obtain ⟨S, ok⟩ := plot
  obtain ⟨f, e, tb⟩ := tablePart S.g S.T S.T S.key
  obtain ⟨l, hl, h⟩ := stands_at ok (o := tableAt S.g f e) (fun m => let ⟨γ, a, v, q, _, st⟩ := tb m; ⟨γ, a, v, q, st⟩) 32 le_rfl
  obtain ⟨_, a, -, -, mem, -⟩ := tb 0
  obtain ⟨bu, ca, st, -, -⟩ := (h 0).ends
  let o := tableAt S.g f e 0
  let junk : Bytes := encode [List.ofFn (o (.inr (.inl (hashIn "cohort" [[]]))) : Dig)]
  have short : junk.length < 2 ^ 64 := lt_of_le_of_lt (parts_le (n := 64) (by norm_num) (List.forall_mem_singleton.2 List.length_ofFn.le)) (by simp)
  have back : decodeParts junk = some [List.ofFn (o (.inr (.inl (hashIn "cohort" [[]]))) : Dig)] := MoulinHelped.Byte.decode_encode _ (short.trans (Nat.pow_lt_pow_right (by norm_num) (by norm_num)))
  have nj : ∀ x ∈ l, joining (G := Tri) (.inr x.2) = none := fun x m => by
    obtain ⟨n, -, e⟩ := hl x m
    rw [e, bid]; split_ifs <;> rfl
  refine ⟨Tri, kem, o, l, ⟨S.key, [], junk, [], junk, o (.inr (.inl (hashIn "holds" [junk]))), Keys.Making.Seen.blank S.key⟩, trio_ok, fun _ => (by decide : 0 < 2), kem_sized, Seen.even_codes.1,
    MoulinHelped.ByteMove.Wit.plain_fail, tri_fits, Hop.eval o ((sending kem l).serve rule.answer start), ?_, by rw [sending_eq]; exact mem _, ?_⟩
  · have := mem (sending kem l)
    rw [sending_eq]
    unfold Model.play at this ⊢
    simp only [serve_same l nj]
    exact this
  have no (y) : ¬ Reports (after o l start) y junk := fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, e⟩ => by
    have := congrArg List.length (MoulinHelped.Byte.encode_inj _ _ (short.trans (Nat.pow_lt_pow_right (by norm_num) (by norm_num))) e)
    simp at this
  have win (cap : Log (layered W) → Prop) (hc : cap (seen (after o l start))) :
      fixed o (falseFile Reports cap ⟨S.key, [], junk, [], junk, o (.inr (.inl (hashIn "holds" [junk]))), Keys.Making.Seen.blank S.key⟩ (after o l start)) = .pure True := by
    unfold falseFile fn
    refine (fixed_first o _ _).trans ((fixed_first o _ _).trans ((fixed_first o _ _).trans ((fixed_first o _ _).trans ?_)))
    have acc (m) : fixed Chain.table (KeyOnly.accepts hash 55 (S.key.pk 0) m (Keys.Making.Seen.blank S.key)) = .pure True := MoulinHelped.Witness.More.accepted_zero S.key _ m _ fun _ => rfl
    show fixed o (Prog.via _ (Prog.via _ _ : Prog _ _ Prop) >>= _) = _
    rw [Hop.fixed_bind, Common.via_via, Sessions.fixed_through _ Chain.table _ fun z => by exact congrArg PMF.pure (congrFun ok.table z)]
    erw [acc]
    rw [PMF.pure_bind]
    refine congrArg PMF.pure (eq_true ⟨trivial, ⟨rfl, by rw [cohortIn, back]; rfl⟩, ⟨by simp, by simp only [List.forall_mem_cons]; exact ⟨short, short, by simp, by simp, nofun⟩⟩, st,
      no _, fun ⟨k, s, ts, _, _, _, _, _, big, app⟩ => ?_, bu, hc⟩)
    obtain ⟨j, hj⟩ : s.Nonempty := card_pos.1 (big ▸ (by decide : 0 < 2))
    obtain ⟨i, -, run, o, n, m⟩ := app j (mem_sdiff.2 ⟨hj, notMem_empty _⟩)
    cases ((h 0).marks _ _ _ _ _ m).1
  exact ⟨no, List.forall_mem_cons.2 ⟨win _ ca, List.forall_mem_cons.2 ⟨win _ ca.1, nofun⟩⟩⟩
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Signing
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
theorem false_filed : FalseFiled := Signing.falseFiled
theorem strays : Strays := Seen.strays
theorem misleads : Misleads := fun _ _ _ _ _ i run p task period seed key old new f h hi hf hz no r m => leaves_at (Filed.one_step h i hi run p task period seed key old new f hf hz no) r m
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making

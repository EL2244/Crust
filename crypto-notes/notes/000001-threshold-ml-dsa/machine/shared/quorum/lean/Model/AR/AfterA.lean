import Model.AR.FmA
import Model.AR.FiC
import Model.AR.AvS
import Model.AR.FaceX
import Model.AR.PsA
import Model.AX.Lost
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1}
/-! Facts pass to other corrupt sets and other labels. -/

def Cx.recor (c : Cx) (g : Nat → Fin 128 → Bool) (h : ∀ d, ((c.U.com d).parties.filter (g d)).length ≤ (c.U.com d).f) : Cx := { c with U := c.U.recor g h }
section
variable {x : SB K} {a b n : KN K} {i j : Id} {cx lo hi}
theorem af_half {q w} (o : HotB x a) (t : HalfN x a q w) : HotB x w := by
  cases a <;> first | (obtain ⟨_, _, rfl⟩ := t; exact .inl rfl) | (cases (show _ = _ from t); exact o)
theorem af_pairHot (h : PairN x a b i j cx lo hi n) (ha : HotB x a) (hb : HotB x b) : Hot x n := by
  obtain ⟨u, v, h1, h2, pn⟩ := h
  have hu := af_half ha h1; have hv := af_half hb h2
  rw [pn]; split
  · trivial
  · split; exact ⟨hu, hv⟩; exact ⟨hv, hu⟩
theorem af_swap (h : PairN x b a j i cx lo hi n) (lt : j < i) (p : isPair n = true) : PairN x a b i j cx lo hi n := by
  obtain ⟨u, v, h1, h2, pn⟩ := h
  have nl : ¬ i < j := fun q => absurd (Nat.lt_trans q lt) (Nat.lt_irrefl _)
  refine ⟨v, u, h2, h1, ?_⟩
  subst pn
  cases u <;> cases v <;> first | cases p; done | simp only [lt, nl, if_true, if_false]
/-- The memo alone gives PairM. -/
theorem PairM.of_memo (so : Sound x) {h m} (e : look x.2.L.memo (if i < j then .pair a b i j cx lo hi else .pair b a j i cx lo hi) = some (h, m)) :
    PairM x a b i j cx lo hi (x.1.name h) := by
  obtain ⟨k, o⟩ := so.lab.memo _ _ _ e
  obtain ⟨lt, f⟩ := so.lab.fits _ _ k
  refine ⟨h, m, e, lt, rfl, o.imp (fun q => ?_) fun ⟨q, r⟩ => ?_⟩
  · subst q; split at f
    · exact f.2.2.2.2
    · exact af_swap f.2.2.2.2 f.1 f.2.2.2.1
  · have w : HotB x a ∧ HotB x b := by
      split at q
      · exact q
      · exact ⟨q.2, q.1⟩
    refine ⟨w.1, w.2, ?_⟩
    rcases r with r | ⟨r, l⟩
    · cases m <;> first | cases r; done | skip
      rw [f.2]; exact ⟨trivial, .inl rfl⟩
    · cases m <;> first | cases r; done | skip
      obtain ⟨v, l⟩ := Option.isSome_iff_exists.1 l
      have t := (so.lab.lab _ (bx_mem l)).1
      exact ⟨af_pairHot f.2.2.2.2 t.1 t.2, .inr f.2.2.2.1⟩
end
section
variable {c : Cx} {g : Nat → Fin 128 → Bool} {h : ∀ d, ((c.U.com d).parties.filter (g d)).length ≤ (c.U.com d).f} {s : RWorld K} {x : SB K}
  {P : RProc K} {L : AK.LSt K}
theorem tr_sealedAt {y w G k} (a : SealedAt x P y w G k) : SealedAt (setL x L) P y w G k := ⟨a.lt, a.name, a.sent⟩
theorem tr_sealed (a : Sealed c.U x P) : Sealed (c.recor g h).U (setL x L) P := tr_sealedAt a
theorem tr_chain {rid hd cs th} (a : Chain x c.U rid hd cs th) : Chain (setL x L) (c.recor g h).U rid hd cs th := by
  induction a with
  | first a b d e f => exact .first a b d e f
  | view _ b d ih => exact .view ih b d
theorem tr_chainB {rid hd cs th} (a : ChainB x c.U rid hd cs th) : ChainB (setL x L) (c.recor g h).U rid hd cs th :=
  let ⟨l, cm, rc, e, b⟩ := a; ⟨l, cm, rc, e, tr_chain b⟩
theorem tr_pchain {t I m cs th} (a : PChain x t I m cs th) : PChain (setL x L) t I m cs th := by
  induction a with
  | sign a => exact .sign a
  | view _ b d ih => exact .view ih b d
theorem tr_got {y sum rc th} (a : Got c x P y sum rc th) : Got (c.recor g h) (setL x L) P y sum rc th :=
  ⟨a.rcpt, a.len, a.sum.imp_right fun q => ⟨tr_sealed q.1, q.2⟩, a.hth⟩
theorem tr_took {rid y sum rc th wd ok sd ω} (a : Took c x P rid y sum rc th wd ok sd ω) :
    Took (c.recor g h) (setL x L) P rid y sum rc th wd ok sd ω := ⟨a.pre, tr_got a.got, a.form, a.word, a.tags, a.drawn⟩
variable (so : Sound (setL x L)) (em : L.memo = x.2.L.memo)
include so em
theorem tr_keys {ns cts rc rid th pk rk} (a : KeysUp c x P ns cts rc rid th pk rk) : KeysUp (c.recor g h) (setL x L) P ns cts rc rid th pk rk :=
  ⟨a.seen, a.hrid, a.rcpt, a.len, a.own, a.hth, let ⟨tk, b, d⟩ := a.new; ⟨tk, b, fun e he =>
    let ⟨l, n, dn, _, _, q, _, r, _⟩ := d e he; ⟨l, n, dn, by
      have := PairM.of_memo so (show look L.memo _ = _ from em ▸ q); exact (show (setL x L).1.name _ = _ from r) ▸ this⟩⟩, a.old, a.rk_places, a.rks⟩
theorem tr_core {u ρ} {p : Party} (st : ∀ Q, Static c s x Q → Q.p = p → Static (c.recor g h) s (setL x L) Q) (a : Core c s x P u ρ) (e : P.p = p) :
    Core (c.recor g h) s (setL x L) P u ρ := by
  induction a with
  | first a b d f i j k sk Q q => subst q; exact .first (st _ a e) b (tr_keys so em d) f i j k sk _ rfl
  | run _ b d Q q ih => subst q; exact .run (ih e) (tr_took b) d _ rfl
  | pass _ b d f i Q q ih => subst q; exact .pass (ih e) (tr_took b) d f i _ rfl
  | seed _ b d f i j k l n Q q ih => subst q; exact .seed (ih e) b d f (tr_got i) j k l n _ rfl
  | tz _ b d f i j k l Q q ih => subst q; exact .tz (ih e) b d f (tr_got i) j k l _ rfl
  | tee _ b d f i j k Q q ih => subst q; exact .tee (ih e) b d f (tr_got i) j k _ rfl
  | loaded _ b d f i j k Q q ih => subst q; exact .loaded (ih e) b d f (tr_got i) j k _ rfl
  | storedK _ b d f i j k Q q ih => subst q; exact .storedK (ih e) b d f (tr_got i) j k _ rfl
  | storedR _ b d f i j Q q ih => subst q; exact .storedR (ih e) (tr_took b) d f i j _ rfl
end

/-- The corruption of p: the labels turn into L, the state into σ' and z'. -/
structure Fl (c : Cx) (p : Party) (s : RWorld K) (x : SB K) (σ : Sh K) (z : RW K) (L : AK.LSt K) (σ' : Sh K) (z' : RW K) : Prop where
  inv : Inv c none s x σ z
  can : c.U.Can p
  ek : s.eks p = none
  eqL : L.mk' = x.2.L.mk' ∧ L.memo = x.2.L.memo
  sound : Sound (setL x L)
  corrupted : (∀ q ∈ x.2.L.n.corrupted, q ∈ L.n.corrupted) ∧ (∀ q ∈ L.n.corrupted, q ∈ x.2.L.n.corrupted ∨ q = p) ∧ ((x.2.keys p).isSome → p ∈ L.n.corrupted)
  old : ∀ m, (look x.2.L.n.opn m).isSome → (look L.n.opn m).isSome
  all : (x.2.keys p).isSome → ∀ k i j q ct m, look x.1.encs (k, i, j, .inl q) = some (ct, .base m) → q = p ∨ AK.Under p k.1 → (look L.n.opn m).isSome
  recv : (x.2.keys p).isSome → ∀ ct m, (p, ct, .base m) ∈ x.1.made → (look L.n.opn m).isSome
  sh : σ' = { σ with two := σ'.two, hs := σ'.hs, fin := σ'.fin, marked := σ'.marked, blk := σ'.blk, alts := σ'.alts, line := σ'.line, msgs := σ'.msgs }
  two : ∀ Q, Q ∈ σ'.two ↔ Q ∈ σ.two ∧ Q.p ≠ p
  fin : ∀ e, e ∈ σ'.fin ↔ e ∈ σ.fin ∧ ¬ Left σ p e
  line : ∀ rid r th, look σ'.line (rid, r) = some th ↔ look σ.line (rid, r) = some th ∧ ∃ n ρ, look σ.recs n = some ρ ∧
    (look σ.msgs n).isSome ∧ ρ.x ≠ none ∧ ρ.rid = rid ∧ ρ.P.round = r ∧ ¬ Corrupted (c.add p).U ρ.P.p
  msgs : ∀ n, look σ'.msgs n = look σ.msgs n ∨ (look σ.msgs n = none ∧ ∃ ρ, look σ.recs n = some ρ ∧ ρ.P.p = p)
  own : ∀ n ρ, look σ.recs n = some ρ → ρ.P.p = p → (look σ'.msgs n).isSome
  same : Same (setL x L) z'
  logged : ∀ P u ρ, Core c s x P u ρ → P.p ≠ p → ∀ nm j cs v, Logged z (σ.num ρ.rid) nm P.i j cs v → Logged z' (σ.num ρ.rid) nm P.i j cs v
namespace Fl
variable {c : Cx} {p : Party} {s : RWorld K} {x : SB K} {σ σ' : Sh K} {z z' : RW K} {L : AK.LSt K} {u : Msg} {ρ : Rec K} {m : Inner} {hs : List Nat}
  {P Q : RProc K} (F : Fl c p s x σ z L σ' z')
include F
theorem cor (q : Party) : Corrupted (c.add p).U q ↔ Corrupted c.U q ∨ q = p :=
  AL.cor_addOn.trans (or_congr Iff.rfl ⟨fun h => Prod.ext h.2.1 h.1, fun h => by subst h; exact ⟨rfl, rfl, F.can⟩⟩)
theorem cadd (hd : Head) (j : Id) : ((c.add p).U.par hd).C j = true ↔ (c.U.par hd).C j = true ∨ partyAt hd j = p := by
  rw [C_eq, C_eq]; simp only [Cmt.bad, Bool.and_eq_true]
  exact ⟨fun q => ((F.cor _).1 q.2).imp_left fun w => ⟨q.1, w⟩,
    fun q => q.elim (fun w => ⟨w.1, (F.cor _).2 (.inl w.2)⟩) fun w => ⟨by rw [w]; exact decide_eq_true F.can.1, (F.cor _).2 (.inr w)⟩⟩
theorem more {hd : Head} {j : Id} (a : ((c.add p).U.par hd).C j = false) : (c.U.par hd).C j = false :=
  Bool.eq_false_iff.2 fun w => Bool.eq_false_iff.1 a ((F.cadd _ _).2 (.inl w))
theorem static (a : Static c s x P) (n : P.p ≠ p) : Static (c.add p) s (setL x L) P := by
  have nf : ((c.add p).U.com P.p.1).cor P.p.2 = false := Bool.eq_false_iff.2 fun q => ((F.cor _).1 q).elim (Bool.eq_false_iff.1 a.slot.2) n
  have r := radmit_place (U := (c.add p).U) a.admit a.slot.1 nf a.idx
  obtain ⟨per, sd, k, w, d1, d2, d3, d4, d5, d6⟩ := a.draw
  exact ⟨r.1, a.place, r.2.2.1, a.party, ⟨a.slot.1, nf⟩, a.idx, a.admit, a.kh, a.load, a.pk_lt, a.cts_places,
    ⟨per, sd, k, w, d1, d2, d3, d4, d5, fun e he => let ⟨b1, tg, b2, b3, b4⟩ := d6 e he
      ⟨b1, tg, b2, (congrArg (look · _) F.eqL.1).trans b3, b4.imp_right fun q => ⟨(F.cadd _ _).2 (.inl q.1), q.2⟩⟩⟩, a.noload⟩
theorem static' (a : Static (c.add p) s (setL x L) P) : Static c s x P ∧ P.p ≠ p := by
  have nf := fun q => Bool.eq_false_iff.1 a.slot.2 ((F.cor P.p).2 q)
  have r := radmit_place (U := c.U) a.admit a.slot.1 (Bool.eq_false_iff.2 fun q => nf (.inl q)) a.idx
  obtain ⟨per, sd, k, w, d1, d2, d3, d4, d5, d6⟩ := a.draw
  exact ⟨⟨r.1, a.place, r.2.2.1, a.party, ⟨a.slot.1, Bool.eq_false_iff.2 fun q => nf (.inl q)⟩, a.idx, a.admit, a.kh, a.load, a.pk_lt, a.cts_places,
    ⟨per, sd, k, w, d1, d2, d3, d4, d5, fun e he => let ⟨b1, tg, b2, b3, b4⟩ := d6 e he
      ⟨b1, tg, b2, (congrArg (look · _) F.eqL.1).symm.trans b3, b4.imp_right fun ⟨q, ek, w1, w2⟩ =>
        ⟨((F.cadd _ _).1 q).resolve_right fun v => (by rw [v, F.ek] at w1; cases w1), ek, w1, w2⟩⟩⟩, a.noload⟩, fun q => nf (.inr q)⟩
omit F in
theorem chain {rid hd cs th} (a : Chain x c.U rid hd cs th) : Chain (setL x L) (c.add p).U rid hd cs th :=
  tr_chain (h := fun d => ((c.U.add p).fit d).2.2.2) a
theorem core (a : Core c s x P u ρ) (n : P.p ≠ p) : Core (c.add p) s (setL x L) P u ρ :=
  tr_core (h := fun d => ((c.U.add p).fit d).2.2.2) F.sound F.eqL.2 (fun _ b e => F.static b (e ▸ n)) a rfl
theorem core' (a : Core (c.add p) s (setL x L) P u ρ) : Core c s x P u ρ ∧ P.p ≠ p :=
  ⟨tr_core (c := c.add p) (g := fun d => (c.U.com d).cor) (h := fun d => (c.U.fit d).2.2.2) (x := setL x L) (L := x.2.L) F.inv.sound F.eqL.2.symm
    (fun _ b _ => (F.static' b).1) a rfl, (F.static' a.static).2⟩
theorem sent (a : Sent c s x P m hs ρ) (n : P.p ≠ p) : Sent (c.add p) s (setL x L) P m hs ρ :=
  let ⟨u, b, d⟩ := a.core; ⟨⟨u, F.core b n, d⟩, a.round, a.tags, a.log⟩
theorem sent' (a : Sent (c.add p) s (setL x L) P m hs ρ) : Sent c s x P m hs ρ ∧ P.p ≠ p :=
  let ⟨u, b, d⟩ := a.core; ⟨⟨⟨u, (F.core' b).1, d⟩, a.round, a.tags, a.log⟩, (F.core' b).2⟩
theorem twoF {rid} (a : Two σ Q rid) (n : Q.p ≠ p) : Two σ' Q rid := ⟨(F.two _).2 ⟨a.1, n⟩, a.2⟩
theorem anc (a : Anc σ P) (n : P.p ≠ p) : Anc σ' P := let ⟨Q, b, d, e⟩ := a; ⟨Q, (F.two _).2 ⟨b, d ▸ n⟩, d, e⟩
theorem recsE : σ'.recs = σ.recs := by rw [F.sh]
theorem saidE : σ'.said = σ.said := by rw [F.sh]
theorem reg {n} (a : Reg c s x σ n P m hs ρ) (ne : P.p ≠ p) : Reg (c.add p) s (setL x L) σ' n P m hs ρ :=
  ⟨F.sent a.sent ne, tr_sealedAt a.sealed, F.anc a.anc ne, a.name, F.recsE ▸ a.entry⟩
theorem reg' {n} (a : Reg (c.add p) s (setL x L) σ' n P m hs ρ) : Reg c s x σ n P m hs ρ :=
  ⟨(F.sent' a.sent).1, ⟨a.sealed.lt, a.sealed.name, a.sealed.sent⟩, let ⟨Q, b, d⟩ := a.anc; ⟨Q, ((F.two _).1 b).1, d⟩, a.name, F.recsE ▸ a.entry⟩
theorem msgF {n} (a : look σ.msgs n = some m) : look σ'.msgs n = some m :=
  (F.msgs n).elim (·.trans a) fun q => by rw [q.1] at a; cases a
theorem msgB {n} (a : Reg c s x σ n P m hs ρ) (ne : P.p ≠ p) : look σ'.msgs n = look σ.msgs n :=
  (F.msgs n).resolve_right fun ⟨_, r, e1, e2⟩ => by
    obtain ⟨_, co⟩ := a.sent.core'
    rw [a.entry] at e1; cases e1; rw [co.pr.entry] at e2; exact ne e2
theorem opn (a : Open c s x σ P m ρ) (ne : P.p ≠ p) : Open (c.add p) s (setL x L) σ' P m ρ :=
  ⟨let ⟨hs, r⟩ := a.1; ⟨hs, F.reg r ne⟩, F.msgF a.2⟩
theorem opn' (a : Open (c.add p) s (setL x L) σ' P m ρ) : Open c s x σ P m ρ ∧ P.p ≠ p :=
  let ⟨hs, r⟩ := a.1; ⟨⟨⟨hs, F.reg' r⟩, (F.msgB (F.reg' r) (F.sent' r.sent).2).symm.trans a.2⟩, (F.sent' r.sent).2⟩
theorem under : ∀ {n : KN K}, Under x n → Under (setL x L) n
  | .hedge _, a => F.corrupted.1 _ a | .der k _, a => under (n := k) a | .val _, a => a | .base _, a => a | .pair .., a => a | .vk .., a => a
theorem hotB {a} (b : HotB x a) : HotB (setL x L) a := b.imp_right fun ⟨m, d, e⟩ => ⟨m, d, F.old m e⟩
theorem hot : ∀ {n : KN K}, Hot x n → Hot (setL x L) n
  | .hedge _, a => F.corrupted.1 _ a | .der k _, a => hot (n := k) a | .val _, a => a | .base _, a => a
  | .pair .., a => ⟨F.hotB a.1, F.hotB a.2⟩ | .vk .., a => a
theorem gone {n} (a : Gone x n) : Gone (setL x L) n := let ⟨t, i, w, ids, l, e, b⟩ := a; ⟨t, i, w, ids, l, e, fun k q => F.hot (b k q)⟩
theorem felt : ∀ q ∈ L.n.corrupted, Corrupted (c.add p).U q := fun q a => (F.cor q).2 ((F.corrupted.2.1 q a).imp_left (F.inv.felt q))
end Fl

end E2E.AR

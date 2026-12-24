import Refine.RangeKeys.Proof.Game.Oracles
import Refine.RangeKeys.Proof.Game.Decide
import Refine.RangeKeys.Proof.Card
import Refine.Nilas.Proof.Game.Win
/-! # A forgery in the code's game is one in the model's -/
noncomputable section
namespace Refine.RangeKeys.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Bridge Classical Function
open Refine.Nilas (label eval eval_pure eval_bind eval_call first terms encodeList)
open Refine.Nilas.Code (value)
open _root_.RangeKeys (Party Op Cover Forgery Ending Full.Point Full.Move Full.host)

variable {Y : Setting} {T : Table Y.sam} {a : Rho × Mat} {k : Fin Y.n → Bytes × Y.SK} {grp : shape.Group}

open Refine.Nilas.Code (fixed_true fixed_ret mem_support_mapM mem_pure_true sigOf_inj encode_keyOf fixed_bind forall₂_mem_right)

theorem each_ret {Q α : Type} {R : Q → Type} {n : ℕ} (v : Fin n → α) :
    (each n fun i => (Prog.ret (v i) : Prog Q R α)) = Prog.ret v := by
  induction n with
  | zero => exact congrArg Prog.ret (Subsingleton.elim _ _)
  | succ n ih =>
    show Prog.bind (Prog.ret (v 0)) (fun a => Prog.bind (each n fun i => Prog.ret (v i.succ)) fun w => Prog.ret (Fin.cons (α := fun _ => α) a w)) = _
    rw [ih fun i => v i.succ]
    exact congrArg Prog.ret (Fin.cons_self_tail v)
theorem fixed_via_h {β : Type} (p : Prog Bytes (fun _ => Out) β) :
    Common.fixed T (p.via fun x => _root_.RangeKeys.Full.read (X := eight Y.sam) (.h x)) = Common.fixed (fun x => T (.h x)) p := by
  induction p with
  | ret a => rfl
  | draw l c ih => exact congrArg l.bind (funext ih)
  | ask x c ih => exact ih _
theorem quorum_mono {G : _root_.RangeKeys.Setting} {P P' : Party G → Prop} (h : _root_.RangeKeys.Quorum P)
    (hp : ∀ j ∉ G.C, P j → P' j) : _root_.RangeKeys.Quorum P' := by
  unfold _root_.RangeKeys.Quorum at *
  refine h.trans (Nat.add_le_add_right (Finset.card_le_card fun j hj => ?_) _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact ⟨hj.1, hp j hj.1 hj.2⟩
theorem read_signer {p : Proc} {y} (h : p.read = .signer y) : ∃ z, p = .signer z ∧ signerOf z = y := by
  cases p <;> cases h; exact ⟨_, rfl, rfl⟩
/-- Each request that the model holds, the code's notes count as approved. -/
theorem held_sub {s L m} (rel : Rel T a k s L m) {pk : PK} {msg pkb : Bytes} (hpk : pk.encode = pkb) :
    m.1.heldOn a pk msg ⊆ approved s pkb msg := by
  intro e he
  simp only [_root_.RangeKeys.State.heldOn, Finset.mem_filter] at he
  obtain ⟨hmem, l, π, r, t, hr, rm, ht, ek⟩ := he
  obtain ⟨bad, hon⟩ := rel.honest
  have hl : l ∉ Y.C := fun c => by have := (rel.corrupt e.1 l c).2; rw [hr.1] at this; cases this
  obtain ⟨-, plays, -, nt⟩ := hon e.1 l hl
  have ask : (s.notes e.1 l).asked e.2 = some (r.msg, r.mu) := by rw [nt.asked, hr.2.1]; rfl
  obtain ⟨y, hy⟩ := nt.signer ⟨_, by rw [ask]; exact nofun⟩
  obtain ⟨z, hz, rfl⟩ := read_signer hy
  rw [hy] at plays
  obtain ⟨π', -, -, -, -, ⟨t', ht', hpk'⟩, -⟩ := plays
  obtain rfl : t' = t := Option.some.inj (ht'.symm.trans ht)
  refine Finset.mem_filter.2 ⟨hmem, l, hl, z, hz, ?_, _, ask, rm, ?_⟩
  · rw [← hpk, ← ek]; exact hpk'
  · refine quorum_mono hr.2.2 fun j hj ec => ?_
    obtain ⟨_, r', hr', e1, -⟩ := ec
    obtain ⟨-, -, -, ntj⟩ := hon e.1 j hj
    exact ⟨(r'.msg, r'.mu), by rw [ntj.asked, hr']; rfl, e1⟩

theorem win_carries (h : Ready T a k grp) {s L m} (rel : Rel T a k s L m) (E : Fin Y.G.D ↪ Party Y.G) {o : Output}
    (w : Forged T a k grp o s) : let f := o.read (groupOf a k) E
    Common.fixed T ((_root_.RangeKeys.passes a (fun i => (k i).1) f).via fun x => _root_.RangeKeys.Full.read (.h x)) = PMF.pure True ∧
      ((m.1.heldOn a f.pk f.msg).card < f.sigs.length ∨ ∃ i, f.who i ∉ Y.C ∧ (f.who i, vouchString f.pk f.terms) ∉ m.1.vouched) := by
  intro f
  have U : Under (Y.X (based Y a)) (based Y a) grp (groupOf a k) := ⟨h.ok.wide, h.ok.runs _ (plain_based.lengths h.ok), h.group⟩
  rcases w with b | ⟨hl, w⟩
  · exact absurd b rel.whole
  obtain ⟨rc, ec, hrc⟩ := spec_imp_exists ((cards (based Y a) (groupOf a k)).1 (X := Y.X (based Y a)) grp U o.card hl)
  rw [Refine.Nilas.Code.value_ok ec] at w
  rcases rc with c | e
  swap
  · exact w.elim
  obtain ⟨hck, good⟩ := hrc
  dsimp only at w
  obtain ⟨nd, cnt, sg⟩ := w
  set x := bytes o.card.val with hx
  unfold checkCard at hck
  split at hck
  · cases hck
  rename_i c0
  obtain ⟨⟨τ, a'⟩, hrt, hck⟩ := bind_ok hck
  dsimp only at hck
  split_ifs at hck with c1 c2 cρ c3
  obtain ⟨hpk, hτ⟩ := Prod.mk.inj (Except.ok.inj hck)
  have hY := h.ok
  have hn : (groupOf a k).n = Y.n := rfl
  have hf : (groupOf a k).f = Y.G.f := rfl
  rw [not_or, not_not, not_not] at c1
  have lenS : (numbers (cut x a' ((groupOf a k).f + 1))).length = Y.G.D := by
    rw [numbers, List.length_map, cut_length, c1.1]; unfold _root_.RangeKeys.Setting.D; rw [← hf]; ring_nf; omega
  have ex : ∃ who : Fin Y.G.D ↪ Party Y.G, List.ofFn (fun j => (who j).val + 1) = numbers (cut x a' ((groupOf a k).f + 1)) := by
    obtain ⟨E', hE'⟩ := embed (N := Y.G.N) lenS (rising_nodup c1.2) fun i hi => by have := c1.2.2 i hi; rw [hn] at this; exact this
    exact ⟨E', hE'.symm⟩
  have rd : (readTerms x 1952).toOption.getD (⟨0, 0, []⟩, 0) = (τ, a') := by rw [hrt]; rfl
  have fpk : f.pk = Refine.Nilas.Code.keyOf (based Y a).mat (x.take 1952) := rfl
  have fterms : f.terms = (groupOf a k).h ++ τ.bytes := by simp only [f, Output.read, ← hx, rd]
  have fwho : f.who = ex.choose := by
    simp only [f, Output.read, ← hx, rd]
    exact dif_pos ex
  have fvouch : ∀ j : Fin Y.G.D, f.vouches j = cut x (a' + ((groupOf a k).f + 1) + (groupOf a k).sigLen * j.val) (groupOf a k).sigLen := fun j => by
    simp only [f, Output.read, ← hx, rd]
  have fmsg : f.msg = Nilas.formatted (bytes o.ctx.val) (bytes o.M.val) := rfl
  have fsigs : f.sigs = o.sigs.map fun σ => Refine.Nilas.Code.sigOf (bytes σ.val) := rfl
  have l1952 : (x.take 1952).length = 1952 := by rw [List.length_take]; omega
  have enc : f.pk.encode = bytes c.pk.val := by
    rw [fpk, encode_keyOf _ l1952 (Vector.replicate 6 (Vector.replicate 5 (Vector.replicate 256 0))), hpk]
  refine ⟨?_, ?_⟩
  · rw [fixed_via_h]
    unfold _root_.RangeKeys.passes
    refine fixed_true _ fun card hc => fixed_true _ fun ok hok => fixed_ret _ ⟨fun i hi => ?_, fun e => ?_, ?_, fun b hb => ?_⟩
    · have e := each_ret (Q := Bytes) (R := fun _ => Out) fun i : Fin Y.G.D =>
        Y.O.verify Y.no ((k (f.who i)).1) (vouchString f.pk f.terms) (f.vouches i) = true
      change card ∈ (Common.fixed _ (each Y.G.D fun i => (Prog.ret _ : Prog Bytes (fun _ => Out) Prop))).support at hc
      rw [e] at hc
      rw [show card = _ from (PMF.mem_support_pure_iff _ _).1 hc]
      have si := (ex.choose_spec)
      have w := congrArg (·[i.val]!) si
      simp only [ofFn_get] at w
      have s := c3.1 i.val (by rw [hf]; exact i.isLt)
      rw [← w] at s
      have li : (Y.listed a fun j => (k j).1) (ex.choose i) = (k (ex.choose i)).1 := if_neg (fwho ▸ hi)
      unfold Group.Signed Group.key at s
      rw [show (groupOf a k).L.keys = List.ofFn (Y.listed a fun j => (k j).1) from rfl, Nat.add_sub_cancel, ofFn_get, li] at s
      show Y.O.verify Y.no (k (f.who i)).1 (vouchString f.pk f.terms) (f.vouches i) = true
      rw [fwho, fvouch, fterms, fpk]
      simp only [vouchString, fix_append h.group.ok.2.2.2.2.2.1, List.drop_left' h.group.ok.2.2.2.2.2.1, statement] at s ⊢
      rw [encode_keyOf _ l1952 (Vector.replicate 6 (Vector.replicate 5 (Vector.replicate 256 0)))]
      exact s
    · show (based Y a).mat (fix 32 (x.take 1952)) = a.2
      exact if_pos e
    · rw [fsigs]
      have e : o.sigs.map (fun σ => Refine.Nilas.Code.sigOf (bytes σ.val)) = (o.sigs.map (·.val)).map (fun l => Refine.Nilas.Code.sigOf (bytes l)) := by
        rw [List.map_map]; rfl
      rw [e]
      refine nd.map_on fun y hy z hz e => ?_
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.1 hy
      obtain ⟨σ', hσ', rfl⟩ := List.mem_map.1 hz
      exact bytes_inj.1 (sigOf_inj (by rw [bytes_length]; exact (sg σ hσ).1) (by rw [bytes_length]; exact (sg σ' hσ').1)
        (sg σ hσ).2.1 (sg σ' hσ').2.1 e)
    · obtain ⟨σ', hσ', hx'⟩ := forall₂_mem_right (mem_support_mapM _ _ _ ok hok) hb
      rw [fsigs] at hσ'
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.1 hσ'
      rw [fpk, fmsg, hpk, (sg σ hσ).2.2] at hx'
      exact mem_pure_true hx'
  · refine cnt.imp (fun cnt => ?_) fun ⟨i, hi, mem, un⟩ => ?_
    · rw [fsigs, List.length_map, fmsg]
      exact lt_of_le_of_lt (Finset.card_le_card (held_sub rel enc)) cnt
    · have at' : a' = 1952 + τ.bytes.length := by
        unfold readTerms at hrt; dsimp only at hrt; split at hrt <;> cases hrt
        simp only [Nilas.Terms.bytes, nilas_le, List.length_append, le_length, cut_length]; omega
      rw [← hτ, ← at', show Y.f = (groupOf a k).f from rfl, ← ex.choose_spec] at mem
      obtain ⟨j, hj⟩ := List.mem_ofFn.1 mem
      obtain rfl : ex.choose j = i := Fin.ext (Nat.succ_injective hj)
      refine ⟨j, fwho ▸ hi, fun b => ?_⟩
      obtain ⟨κ, b⟩ := rel.vouched _ b
      refine un κ ?_
      simp only [vouchString, fterms, fix_append h.group.ok.2.2.2.2.2.1, List.drop_left' h.group.ok.2.2.2.2.2.1, enc, fwho] at b
      rw [statement, ← hτ]; exact b

end Refine.RangeKeys.Code

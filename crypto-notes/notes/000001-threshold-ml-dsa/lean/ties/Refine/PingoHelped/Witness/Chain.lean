import Refine.Pingo.Witness.Chain
import Refine.PingoHelped.Witness.Run
import Refine.PingoHelped.Witness.World
/-! # The engine passes on zeros up to Open and on its own kept value at Verdict -/
noncomputable section
namespace Refine.PingoHelped.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo Refine.Pingo Refine.Pingo.Witness
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open Fips204.Twin

def pid₁ : ℕ := block "pingo/pool" [.replicate 64 0, request [0, 1, 2, 3, 4] 1 1 ++ [0, 1, 2].flatMap two,
  .replicate 128 0 ++ (le 32 (block "pingo/fresh" [.replicate 64 0]) ++ .replicate 0 0)]
open Fips204.Keccak in
set_option maxRecDepth 100000 in
theorem chain_ends : now pid₁ (runs lens 1) = true := by
  rewrite [runs_eq, pid₁, show block = fun l p => Fips204.Twin.stream 136 4
    (bytepad (encodeString [] ++ encodeString (label l)) 136 ++ p.flatMap encodeString) 1 from rfl, Fips204.Keccak.bytepad_fun, Fips204.Keccak.encodeString_fun, Fips204.Keccak.leftEncode_fun]; decide +kernel
theorem by_circuit {Γ Γ' : Family} (a : Γ.row.active = Γ'.row.active) (b : Γ.row.nE = Γ'.row.nE) (c : Γ.row.far = Γ'.row.far) (n : ℕ) :
    Rig.batch Γ n = Rig.batch Γ' n ∧ ∀ r, Rig.width Γ n r = Rig.width Γ' n r := by
  unfold Rig.width Rig.shown Rig.batch Rig.sentIn Rig.circuit
  rw [a, b, c]
  exact ⟨rfl, fun _ => rfl⟩
theorem alike (n : ℕ) : Rig.batch triangle n = Rig.batch family n ∧ ∀ r, Rig.width triangle n r = Rig.width family n r :=
  by_circuit (by decide) (by decide) (by decide) n
theorem levels_three : Engine.levels (Rig.batch triangle 1) = 3 := by rw [(alike 1).1]; exact level_count.1

open Engine.Setting (last advance toward shownCoins IsLevel replies)
def Keeps' (R : Rig triangle) (L : R.G.Lay) (key : engine.Parts) (H : engine.Engine → R.G.View → Prop) : Prop := ∀ e v, H e v → engine.Engine.at_verdict e = .ok (decide (last L ≤ v.len)) ∧ ∀ x : Slice U8,
    engine.Engine.step_on e key x ⦃ r => Res (fun
      | .Send e' out, .inl y => H e' y.1 ∧ bytes out.val = y.2
      | .Pass c, .inr y => nats c.masked.val = y.1 ∧ bytes c.digest.val = y.2
      | _, _ => False) r (R.stepOn L v (bytes x.val)) ⦄
section Run
variable {R : Rig triangle} {L : R.G.Lay} {key : engine.Parts} {O : Outside} {live} (M : MeetsEngine key O live) {H : engine.Engine → R.G.View → Prop}
  (hH : Keeps' R L key H) (h1 : L.atts.length = 1)
def Inv (live : engine.Engine → ℕ → Prop) (H : engine.Engine → R.G.View → Prop) (e : engine.Engine) (v : R.G.View) : Prop :=
  H e v ∧ live e 1 ∧ ∀ s ∈ v.steps, s.1.1 = 0
include M hH
theorem inv_step {e v} (h : Inv live H e v) (x : Bytes) (hx : x.length < 2 ^ 32) {y} (hy : R.stepOn L v x = .ok y) :
    O.verdict e = decide (last L ≤ v.len) ∧ match y with
      | .inl y => ∃ e' out, O.step e x = some (.ok (.inl (e', out))) ∧ H e' y.1 ∧ live e' 1
      | .inr y => O.step e x = some (.ok (.inr y)) := by
  refine ⟨Result.ok_injective ((M.verdict e).symm.trans (hH e v h.1).1), ?_⟩
  let s : Slice U8 := .from (unbytes x) (by have := usize_big; rw [unbytes_length]; omega)
  have es : bytes s.val = x := by simp [s]
  obtain ⟨r, e1, a⟩ := spec_imp_exists ((hH e v h.1).2 s)
  have b := M.step e 1 s h.2.1
  rw [es] at a b
  rw [hy] at a
  rw [e1] at b
  generalize O.step e x = o at b
  rcases o with _ | o
  · exact absurd b ok_not_div
  replace b := (spec_ok _).1 b
  rcases r with (⟨e', out⟩ | c) | _ <;> rcases y with y | y <;> rcases o with _ | (o | o) <;> try first | exact a.elim | exact b.elim
  · exact ⟨e', o.2, by rw [b.1], a.1, b.2.2⟩
  · obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2, -⟩ := b
    rw [show o = y from Prod.ext (b1.symm.trans a1) (b2.symm.trans a2)]
include h1
omit M hH in
theorem last_eq : last L = 29 := by
  have : Engine.Setting.count L = Rig.batch triangle 1 := by simp [Engine.Setting.count, Engine.Setting.pairs, Rig.batch, List.length_flatMap, h1]
  rw [Engine.Setting.last, this, levels_three]; rfl
theorem one {e v} (h : Inv live H e v) (hv : v.len < 29) (k : ℕ) (hk : k = (Rig.width triangle 1 (v.len + 1) + 7) / 8) (hk' : k < 2 ^ 32)
    (hn : IsLevel L (v.len + 1) → ¬ Engine.IsNode R.τ.byte (R.τ.get (read (stream cshake "pingo/coin-chain" [two (v.len + 1), List.ofFn v.now, .replicate k 0]) 64 32))) :
    ∃ e' v', Steps O e e' ∧ Inv live H e' v' ∧ v'.len = v.len + 1 ∧
      List.ofFn v'.now = read (stream cshake "pingo/coin-chain" [two (v.len + 1), List.ofFn v.now, .replicate k 0]) 0 64 := by
  have l := last_eq h1
  have z : number (List.replicate k (0 : Fin 256)) = 0 := by
    rw [number, List.map_replicate]; exact Nat.ofDigits_replicate_zero ..
  have rd : R.G.read L (v.len + 1) (.replicate k 0) = some (R.decode 1 (v.len + 1) (.replicate k 0)) := by
    show (if _ then _ else _) = _
    rw [h1, if_pos ⟨by rw [List.length_replicate, hk], by rw [z]; positivity⟩]
  let a := R.chain (.chain (v.len + 1) v.now (.replicate k 0))
  let v' := v.snoc (Engine.Setting.keep L (v.len + 1) (R.decode 1 (v.len + 1) (.replicate k 0))) a.2 a.1
  have st : R.stepOn L v (.replicate k 0) = .ok (.inl (v', R.said L v')) := by
    have : Common.fixed R.chain (advance Common.call L v (.replicate k 0)) = pure (some v') := by
      unfold advance
      rw [rd]
      exact congrArg PMF.pure (if_neg fun q : IsLevel L (v.len + 1) ∧ Engine.IsNode R.G.node (a.2 R.G.first) => hn q.1 q.2)
    rw [Rig.stepOn, if_pos (l ▸ hv), sure_pure this]
  obtain ⟨q, e', out, s1, s2, s3⟩ := inv_step M hH h _ (by rwa [List.length_replicate]) st
  refine ⟨e', v', ⟨by rw [q, l]; simpa using hv, _, _, by rwa [List.length_replicate], s1⟩, ⟨s2, s3, fun s hs => ?_⟩, List.length_append, ?_⟩
  · rcases List.mem_append.1 hs with hs | hs
    · exact h.2.2 s hs
    · obtain rfl := List.mem_singleton.1 hs
      funext p a
      simp [Engine.Setting.keep, Rig.decode, z]
  · have : v'.now = a.1 := by
      simp [v', Engine.Setting.View.now, Engine.Setting.View.len, Engine.Setting.View.snoc, Engine.Setting.View.digest]
    rw [this]; exact ofFn_fix _ _ (Pingo.Witness.read_length ..)
theorem many (l : List ℕ) : ∀ (g : ℕ) {e v}, runs l (v.len + 1) g = true → Inv live H e v → List.ofFn v.now = le 64 g →
    l = (List.range' (v.len + 1) l.length).map (fun r => (Rig.width triangle 1 r + 7) / 8) → (∀ k ∈ l, k < 2 ^ 32) → v.len + l.length < 29 →
    ∃ e' v', Relation.ReflTransGen (Steps O) e e' ∧ Inv live H e' v' ∧ v'.len = v.len + l.length := by
  induction l with
  | nil => exact fun _ e v _ h _ _ _ _ => ⟨e, v, .refl, h, rfl⟩
  | cons k l ih =>
    intro g e v r h hg hl hk hv
    rw [runs, now_eq, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.blt_eq] at r
    rw [List.length_cons, List.range'_succ, List.map_cons, List.cons.injEq] at hl
    rw [List.length_cons] at hv
    obtain ⟨e', v', s, h', l', g'⟩ := one M hH h1 h (by omega) k hl.1 (hk k (by simp)) fun q => by
      rw [hg, read_block _ (by decide) _ _ _ (by norm_num)]
      exact no_node _ _ (r.1.resolve_left (by have : 25 < v.len + 1 := q.1; omega))
    rw [hg, read_block _ (by decide) _ _ _ (by norm_num), pow_zero, Nat.div_one] at g'
    obtain ⟨e'', v'', s', h'', l''⟩ := ih _ (l' ▸ r.2) h' g' (l' ▸ hl.2) (fun j hj => hk j (by simp [hj])) (by omega)
    exact ⟨e'', v'', .head s s', h'', by rw [l'', l', List.length_cons]; omega⟩
end Run

/-- On the name pid₁ the code's engine goes through its rounds and passes with a coin of zero. -/
theorem passes (hw : Words64) {key : engine.Parts} {K : Pingo.Signer triangle} {turns} (hk : IsParts key K turns) {O : Outside} {live} (M : MeetsEngine key O live) :
    ∃ e₀ out e m dg, O.start (le 64 pid₁) 1 1 = some (e₀, out) ∧ Relation.ReflTransGen (Steps O) e₀ e ∧ O.verdict e = true ∧
      m.length < 2 ^ 32 ∧ O.step e m = some (.ok (.inr ([0], dg))) := by
  obtain ⟨τ⟩ := Eng.tower
  have on : IsParts key { K with blocks := 1, size := 1 } turns := ⟨hk.row, hk.set, hk.place, hk.seeds, hk.pairs⟩
  obtain ⟨R, L, e1, -, e3, -⟩ := Eng.rigs triangle key _ turns τ on (by norm_num)
  obtain ⟨H, a, hH'⟩ := PingoHelped.Eng.engines hw triangle R key turns L (e1 ▸ on) e3 (by rw [e1]; norm_num)
  have hH : Keeps' R L key H := fun e v h => ⟨(hH' e v h).1, fun x => spec_mono ((hH' e v h).2 x) fun r hr => by
    generalize R.stepOn L v (bytes x.val) = o at hr ⊢
    rcases r with (_ | _) | _ <;> rcases o with _ | (_ | _) <;> exact hr⟩
  have h1 : L.atts.length = 1 := by have := congrArg List.length e3.2.1; simpa [e1] using this
  let d : Digest := .from (unbytes (le 64 pid₁)) (by simp)
  have ed : bytes d.val = le 64 pid₁ := by simp [d]
  obtain ⟨_, c, y, rfl, hy⟩ := spec_imp_exists (a d ⟨1#usize, 1#usize⟩ (by rw [e1]; rfl) (by rw [e1]; rfl))
  have b := M.start d ⟨1#usize, 1#usize⟩ (by norm_num) (by norm_num)
  rw [ed, c] at b
  change Glaze.Runs _ (O.start _ 1 1) _ at b
  generalize O.start (le 64 pid₁) 1 1 = o at b ⊢
  rcases o with _ | o
  · exact absurd b ok_not_div
  obtain ⟨_, ⟨⟩, b1, -, b3⟩ := (spec_ok _).1 b
  have r := chain_ends
  rw [now_eq] at r
  obtain ⟨e, v, s, h, l⟩ := many M hH h1 lens pid₁ (e := y.1) (v := ⟨dig d, []⟩) r ⟨hy.1, b3, nofun⟩ ((Nm.ofFn_dig d).trans ed) (lens_eq.trans (List.map_congr_left fun r _ => by rw [(alike 1).2]))
    (by decide) (show 0 + 28 < 29 by norm_num)
  replace l : v.len = 28 := l
  have ll := last_eq h1
  obtain ⟨e', v', s', h', l', -⟩ := one M hH h1 h (by omega) _ rfl (by rw [l, Rig.width, levels_three]; norm_num) fun q => by
    have := q.2; omega
  have z : L.atts.map (shownCoins v'.seen · |>.val) = [0] := by
    obtain ⟨t, ht⟩ := List.length_eq_one_iff.1 h1
    have z0 (p : R.G.circ.P) : replies v'.seen t p = 0 := by
      simp only [replies, Engine.Setting.reply, Engine.Setting.View.seen, List.getElem?_map, Option.map_map]
      cases q : v'.steps[R.G.circ.round p - 1]? with
      | none => rfl
      | some s => exact congrFun (congrFun (h'.2.2 s (List.mem_of_getElem? q)) p) t
    simp [ht, shownCoins, z0, Engine.number]
  have st : R.stepOn L v' (R.τ.put (toward L v' (R.table L) R.K.j R.K.j)) = .ok (.inr ([0], List.ofFn v'.now)) := by
    rw [Rig.stepOn, if_neg (by omega), if_neg (by simp [Eng.put_length]), if_pos (Eng.get_put ..), z]
  obtain ⟨q, f⟩ := inv_step M hH h' _ (by rw [Eng.put_length]; norm_num) st
  exact ⟨y.1, o.2, e', _, _, by rw [b1], s.tail s', by rw [q]; simp; omega, by rw [Eng.put_length]; norm_num, f⟩

end Refine.PingoHelped.Witness

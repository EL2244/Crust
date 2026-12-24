import Refine.RangeKeys.Proof.Game.Deals
import Refine.RangeKeys.Proof.Game.Opening
import RangeKeys.Proof.Through
/-! # Honest dealings and the strings of vouches -/
noncomputable section
namespace Refine.RangeKeys.Bridge
open Common Rust Spec Classical Function
open Refine.Nilas (label eval eval_pure eval_bind eval_call bodyBytes padBytes)
open _root_.RangeKeys (Setting Party Label Op Cover Coins Request Ask Need act real Full.poly Full.Point Full.Move Full.host)

variable {g : Group} {O : Oracles}

theorem streams_iff (hg : g.Ok) {i m : ℕ} (hi : 1 ≤ i ∧ i ≤ g.n) (hm : 1 ≤ m ∧ m ≤ g.n) :
    g.Streams i m ↔ ∃ j < g.f, (i + j) % g.n + 1 = m := by
  obtain ⟨a, b, c, d, -⟩ := group_sizes hg
  have md : ∀ x, x < 2 * g.n → x % g.n = if x < g.n then x else x - g.n := fun x hx => by
    split
    · exact Nat.mod_eq_of_lt ‹_›
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  unfold Group.Streams
  rw [md _ (by omega)]
  constructor
  · intro h
    refine ⟨(if m + g.n - i < g.n then m + g.n - i else m + g.n - i - g.n) - 1, by omega, ?_⟩
    rw [md _ (by split <;> omega)]; split_ifs at h ⊢ <;> omega
  · rintro ⟨j, hj, e⟩
    rw [md _ (by omega)] at e; split_ifs at e ⊢ <;> omega
theorem base_get (g : Group) (i : ℕ) {j : ℕ} (hj : j < g.f) : (g.base i)[j + 1]! = (i + j) % g.n + 1 := by
  simp [Group.base, hj]

theorem uniform : Uniform := fun G g hg hN l => by
  have hf : G.f = g.f := by unfold _root_.RangeKeys.Setting.f Group.f; rw [hN]
  obtain ⟨nd, le⟩ := base_nodup hg (l.val + 1)
  obtain ⟨E, hE⟩ := embed (n := G.f) (N := G.N) (S := (g.base (l.val + 1)).tail) (by simp [base_length, hf]) nd.tail fun i hi =>
    ⟨by obtain ⟨j, -, rfl⟩ := List.mem_map.1 hi; omega, hN ▸ le i (List.mem_of_mem_tail hi)⟩
  refine ⟨E, congrArg _ hE, fun m => ?_, fun M _ _ _ v => ?_⟩
  · rw [streams_iff hg ⟨by omega, hN ▸ l.isLt⟩ ⟨by omega, hN ▸ m.isLt⟩]
    have : m.val + 1 ∈ (g.base (l.val + 1)).tail ↔ m ∈ Set.range E := by
      rw [hE, List.mem_ofFn]; exact exists_congr fun k => ⟨fun e => Fin.ext (Nat.succ_injective e), fun e => e ▸ rfl⟩
    rw [← this]; simp [Group.base]
  · have h128 : G.N ≤ 128 := hN ▸ (group_sizes hg).2.1
    refine Finite.surjective_iff_bijective.1 fun u => ⟨_root_.RangeKeys.coefOf E v u, funext fun k => ?_⟩
    exact (_root_.RangeKeys.through_coef h128 v u (E k)).trans (_root_.RangeKeys.through_at h128 v u k)

theorem flatMap_cut {α β : Type} [Inhabited α] [Inhabited β] (rows : List α) (f : α → List β) {m : ℕ} (hf : ∀ r, (f r).length = m) :
    (rows.flatMap f).length = m * rows.length ∧
      (List.range rows.length).map (fun j => cut (rows.flatMap f) (m * j) m) = rows.map f := by
  have e : rows.flatMap f = (List.ofFn fun j : Fin rows.length => f rows[j.val]).flatten := by
    conv_lhs => rw [← List.ofFn_getElem (xs := rows), List.flatMap_def, List.map_ofFn]
    rfl
  refine ⟨by rw [e, flatten_length _ fun _ => hf _], List.ext_getElem (by simp) fun j h _ => ?_⟩
  rw [List.getElem_map, List.getElem_map, List.getElem_range, e]
  exact cut_flatten _ (fun _ => hf _) ⟨j, by simpa using h⟩
theorem front_length (d : Dealing) (sid : Bytes) (i : ℕ) : (d.front O g sid i).length = 128 + 64 * g.n := by
  rw [Dealing.front, List.length_append, List.length_append, (flatMap_cut (m := 64) _ _ fun l => by split <;> simp [zeros, leaf, dig]).1]
  simp [dig, Group.parties]

theorem receives : Receives := fun O g sh hg hs sid i P parts seed lasting d hd hi m hm hk => by
  have hd : dealing O g sh sid i P parts seed lasting = .ok d := by
    cases e : dealing O g sh sid i P parts seed lasting <;> rw [e] at hd <;> cases hd; rfl
  obtain ⟨len, rows⟩ := rows_facts hg hd
  have rng : ∀ {x}, x ∈ g.parties → 1 ≤ x ∧ x ≤ g.n := fun h => by have := List.mem_range'_1.1 h; omega
  have pl : (pointsAt g i d.rows m).length = sh.values g := by rw [pointsAt, blend_length, rows 0 (by omega), Shape.values]
  have st : g.Streams i m → pointsAt g i d.rows m = stream O sid i m d.keys[m - 1]!.2 (sh.values g) := fun h => by
    obtain ⟨j, hj, rfl⟩ := (streams_iff hg (rng hi) (rng hm)).1 h
    have r0 := rows 0 (by omega)
    rw [← base_get g i hj, pointsAt_base hg i _ (by omega) (by rw [rows _ (by omega), r0]), base_get g i hj]
    rw [(dealing_ok hd).2.2.2] at r0 ⊢
    simp only [baseRows, List.getElem!_cons_succ, List.getElem!_cons_zero] at r0 ⊢
    rw [r0]; simp [Group.base, hj, Shape.values]
  refine ⟨?_, st⟩
  have fl := front_length (O := O) (g := g) d sid i
  have sc := flatMap_cut d.rows (scores · (sh.lots g) (testWeights O g sh sid i (d.front O g sid i))) fun _ => scores_length ..
  rw [len] at sc
  have cl : claimed g i m (d.header O g sh sid i) = .ok (scores (pointsAt g i d.rows m) (sh.lots g)
      (testWeights O g sh sid i (d.front O g sid i))) := by
    have ll : (lagrange (points (g.base i)) (m : Fq)).length = g.f + 1 := by simp [points, base_length]
    rw [claimed, Dealing.header, List.drop_left' fl, ← sc.1, unpack_pack, pointsAt, rows 0 (by omega),
      (scores_blend (fun j hj => by rw [rows j (ll ▸ hj)]; omega) _).resolve_right (by omega), ← sc.2]
    rfl
  have ne : d.keys[m - 1]!.1 ≠ [] := fun e => by rw [e] at hk; cases hk
  rw [receive, cl, Dealing.header, List.take_left' fl, Dealing.sent, if_neg ne, parcel]
  by_cases c : g.Streams i m
  · simp only [bind, Except.bind, if_pos c, pure, Except.pure, ← st c, if_pos]
  · have sl : (stream O sid i m d.keys[m - 1]!.2 (sh.values g)).length = sh.values g := by simp [stream, vals]
    have l2 : (subVals (pointsAt g i d.rows m) (stream O sid i m d.keys[m - 1]!.2 (sh.values g))).length = sh.values g := by
      rw [subVals, List.length_zipWith, pl, sl, min_self]
    have back : addVals (stream O sid i m d.keys[m - 1]!.2 (sh.values g))
        (subVals (pointsAt g i d.rows m) (stream O sid i m d.keys[m - 1]!.2 (sh.values g))) = pointsAt g i d.rows m :=
      List.ext_getElem (by rw [addVals, List.length_zipWith, l2, sl, pl, min_self]) fun k _ _ => by simp [addVals, subVals]
    rw [if_neg c, List.drop_left' hk, rows 0 (by omega), show 1314 * sh.lots g + 8 = sh.values g from rfl]
    have up := unpack_pack (subVals (pointsAt g i d.rows m) (stream O sid i m d.keys[m - 1]!.2 (sh.values g)))
    rw [l2] at up
    simp only [bind, Except.bind, if_neg c, up, Functor.map, Except.map, back, if_pos]

theorem lots_lengths (hg : g.Ok) {sh : Shape} {sid : Bytes} {i : ℕ} {P parts seed lasting} {d : Dealing}
    (h : dealing O g sh sid i P parts seed lasting = .ok d) :
    d.cms.length = 64 * sh.lots g ∧ d.bodies.length = sh.bodyAt g (sh.lots g) := by
  obtain ⟨-, h1, -⟩ := dealing_ok h
  refine ⟨by rw [Dealing.cms, h1, lots_eq, flatten_length _ fun _ => (form_lengths hg ..).2.2.1], ?_⟩
  rw [Dealing.bodies, h1, formLots, List.flatMap_map]
  generalize vals O _ _ _ _ = fresh
  generalize sh.lots g = n
  induction n with
  | zero => unfold Shape.bodyAt; split <;> simp_all [Shape.keyLots]
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_singleton, (form_lengths hg ..).2.2.2]
    unfold Shape.bodyAt
    split_ifs with a b b
    · omega
    · rw [show sh.keyLots = n + 1 by omega]; simp [Nat.mul_succ]
    · omega
    · rw [show n + 1 - sh.keyLots = n - sh.keyLots + 1 by omega, Nat.mul_succ]; omega
theorem header_length (hg : g.Ok) {sh : Shape} {sid : Bytes} {i : ℕ} {P parts seed lasting} {d : Dealing}
    (h : dealing O g sh sid i P parts seed lasting = .ok d) : (d.header O g sh sid i).length = g.headerLen := by
  rw [Dealing.header, List.length_append, front_length, pack_length, (flatMap_cut _ _ fun _ => scores_length ..).1, (rows_facts hg h).1]; rfl
theorem cut_append {α : Type} (a b c : List α) {m n : ℕ} (hm : a.length = m) (hn : b.length = n) : cut (a ++ b ++ c) m n = b := by
  rw [cut, List.append_assoc, List.drop_left' hm, List.take_left' hn]

theorem passes : Passes := fun O g x req seed lasting rnd y reply hg hs hi e d hd z => by
  intro m k header hm sid shape hk len sl key dec
  obtain ⟨P, hP, e⟩ := bind_ok e
  obtain ⟨d', hd', e⟩ := bind_ok e
  obtain ⟨once, -, e⟩ := bind_ok e
  obtain ⟨σ, -, e⟩ := bind_ok e
  obtain rfl : d' = d := by simpa [dealingOf, hP, hd', Except.toOption] using hd
  have h1 := header_length hg hd'
  obtain ⟨h2, h3⟩ := lots_lengths hg hd'
  have e : reply = d'.header O g x.shape x.sid x.me ++ (once.pub ++ σ) ++ d'.cms ++
      (d'.bodies ++ g.parties.flatMap (d'.sent O g x.sid x.me)) := by cases e; simp only [List.append_assoc]
  have b0 : bodyAt g x.shape 0 = g.headerLen + 7219 + 64 * x.shape.lots g := by simp [bodyAt, cmsAt, Shape.bodyAt, Shape.keyLots]
  have h4 : (once.pub ++ σ).length = 7219 := by
    rw [e] at len; simp only [List.length_append, h1, h2, h3, bodyAt, cmsAt] at len ⊢; omega
  generalize once.pub ++ σ = sea at e h4
  have hh : header = d'.header O g x.shape x.sid x.me := by
    simp only [header, e, List.append_assoc]; exact List.take_left' h1
  have shown : shownTo O g x d' reply m = header ++ sea ++ d'.cms ++ d'.sent O g x.sid x.me m := by
    rw [shownTo, hh, e, List.take_left' (by simp only [List.length_append, h1, h2, h4, b0])]
  have hl : header.length = g.headerLen := hh ▸ h1
  have ne : k.1 ≠ [] := fun e => by rw [e] at hk; cases hk
  have rng := List.mem_range'_1.1 hm
  have leaf' : cut header (128 + 64 * (m - 1)) 64 = leaf O d'.eks[m - 1]! (d'.sent O g x.sid x.me m) := by
    have fm := flatMap_cut (m := 64) g.parties (fun l => if d'.keys[l - 1]!.1 = [] then zeros 64 else
      leaf O d'.eks[l - 1]! (d'.sent O g x.sid x.me l)) fun l => by split <;> simp [zeros, leaf, dig]
    have pl : g.parties.length = g.n := by simp [Group.parties]
    have := congrArg (·[m - 1]!) fm.2
    simp only [pl] at this fm
    rw [range_map_get _ (by omega), getElem!_pos _ (m - 1) (by simp [pl]; omega), List.getElem_map,
      show g.parties[m - 1]'(by omega) = m by simp [Group.parties]; omega, if_neg ne] at this
    rw [← this, hh, Dealing.header, Dealing.front, List.append_assoc, cut, ← List.drop_drop,
      List.drop_left' (by simp [dig]), List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega)]
    rfl
  have ct : cut (header ++ sea ++ d'.cms ++ d'.sent O g x.sid x.me m) (g.headerLen + 7219 + 64 * x.shape.lots g) 1568 = k.1 := by
    rw [cut, List.drop_left' (by simp only [List.length_append, hl, h2, h4]), Dealing.sent, if_neg ne, parcel]
    split
    · exact List.take_of_length_le hk.le
    · exact List.take_left' hk
  have rc := (receives O g x.shape hg hs x.sid x.me P _ seed _ d' (by rw [hd']; rfl) hi m hm hk).1
  have c1 : cut reply g.headerLen 7219 = sea := by rw [e, List.append_assoc _ d'.cms]; exact cut_append _ _ _ h1 h4
  have top : header.take 64 = dig O "range-keys/digests" d'.cms := by
    rw [hh, Dealing.header, Dealing.front, List.append_assoc, List.append_assoc]
    exact List.take_left' (by simp [dig])
  unfold Dealt.verdict
  simp only [shown, sid, shape, ct, dec, Nat.add_sub_cancel_left, key]
  rw [List.append_assoc (header ++ sea), cut_append _ _ _ hl h4, ← List.append_assoc,
    cut_append (header ++ sea) _ _ (by simp [hl, h4]) h2, List.drop_left' (by simp only [List.length_append, hl, h2, h4]),
    List.append_assoc, List.append_assoc, List.take_left' hl, if_neg (not_not.2 ⟨top, leaf', c1 ▸ sl⟩), hh, rc]

theorem encode_length (k : PK) : k.encode.length = 1952 := by
  rw [PK.encode_form, List.length_append, List.length_ofFn, bitPack, List.length_ofFn]
theorem vouches : Vouches := fun F hF => by
  have str := hF.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨fun pk τ pk' τ' e => ?_, fun m pk τ e => ?_, fun x pk τ e => ?_⟩
  · simp only [str, vouchString, Nilas.formatted, List.append_assoc, List.append_cancel_left_eq] at e
    exact (List.append_inj (List.append_inj e (by simp)).2 (by rw [encode_length, encode_length])).1
  · have := congrArg (·[1]!) e
    simp only [str, vouchString, Nilas.formatted] at this
    exact absurd this (by simp only [List.cons_append, List.getElem!_cons_succ, List.getElem!_cons_zero]; decide)
  · unfold checkCard at e
    split at e
    · cases e
    obtain ⟨⟨τ', a⟩, -, e⟩ := bind_ok e
    dsimp only at e
    split_ifs at e with c1 c2 cρ c3
    cases e
    rw [not_or, not_not, not_not] at c1
    obtain ⟨E, hE⟩ := embed (n := F.G.D) (N := F.G.N) (S := numbers (cut x a (F.g.f + 1))) (by
      have := hF.f
      rw [numbers, List.length_map, cut_length, c1.1, Nat.mul_add]; unfold _root_.RangeKeys.Setting.D; omega)
      (rising_nodup c1.2) (hF.2.2.2.1 ▸ c1.2.2)
    refine ⟨by rw [List.length_take]; omega, E, fun j => cut x (a + (F.g.f + 1) + F.g.sigLen * j.val) F.g.sigLen, fun k hk j => ?_⟩
    have := c3.1 j.val (by have := j.isLt; have := hF.f; unfold _root_.RangeKeys.Setting.D at *; omega)
    rw [hE, ofFn_get] at this
    rw [str, vouchString, fix_append hF.1.2.2.2.2.2.1, List.drop_left' hF.1.2.2.2.2.2.1, hk]
    exact this

end Refine.RangeKeys.Bridge

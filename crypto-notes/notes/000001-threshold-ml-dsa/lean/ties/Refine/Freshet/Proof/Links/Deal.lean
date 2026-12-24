import Refine.Freshet.Proof.Links.Join
/-! # The dealing on the vault -/
noncomputable section
namespace Refine.Freshet.Whole.Links
open Aeneas Aeneas.Std Common Rust freshet Spec Prepare Classical Function
open Refine.Nilas (label)
open Refine.RangeKeys (Strings)
open Refine.RangeKeys.Spec (Vals cut zeros pack numbers)
open _root_.Freshet
open _root_.Freshet.Dealing (Point DealOut)
open _root_.RangeKeys (leaves_any leaves_map leaves_bind leaves_mono)
open scoped ENNReal
variable [Lock] {Y : Setting}
open Whole.Frame Hid Oracle
open Refine.RangeKeys.Bridge (ofFn_get cut_flatten flatten_length blend_length)
open Refine.RangeKeys (pack_length)
variable {T : Y.Table} {a : Rho × Mat} {k : Pairs Y} {m : Dealing.State Y.G} {s : State Y} {grp : prepare.shape.Group}
  {g : Group} {L : List Input} {lv : Fin Y.U → Bytes} {t t' : Kept Y} {v v' : Vault Y} {κ : Fin Y.U} {l : Party Y} {R : Fresh Y} {c : Ask} {x : Local}

/-! ## Coins in blocks -/
def glue {n : ℕ} (c : Fin n → Key) (r : Key) : Fin (32 * (n + 1)) → Fin 256 := fun i =>
  (if h : i.val / 32 < n then c ⟨_, h⟩ else r) ⟨i.val % 32, Nat.mod_lt _ (by decide)⟩
omit [Lock] in
theorem glue_cut {n : ℕ} (c : Fin n → Key) (r : Key) : (∀ j : Fin n, cut (List.ofFn (glue c r)) (32 * j.val) 32 = .ofFn (c j)) ∧
    (List.ofFn (glue c r)).drop (32 * n) = .ofFn r := by
  refine ⟨fun j => List.ext_getElem (by have := j.isLt; simp [cut]; omega) fun i h1 h2 => ?_, List.ext_getElem (by simp; omega) fun i h1 h2 => ?_⟩
  · have : i < 32 := by simpa using h2
    have e1 : (32 * j.val + i) / 32 = j.val := by omega
    have e2 : (32 * j.val + i) % 32 = i := by omega
    simp only [cut, List.getElem_take, List.getElem_drop, List.getElem_ofFn, glue, e1, e2, j.isLt, _root_.dite_true]
  · have : i < 32 := by simpa using h2
    have e1 : ¬ (32 * n + i) / 32 < n := by omega
    have e2 : (32 * n + i) % 32 = i := by omega
    simp only [List.getElem_drop, List.getElem_ofFn, glue, e1, e2, _root_.dite_false]
omit [Lock] in
theorem mean_glue {n : ℕ} (F : (Fin (32 * (n + 1)) → Fin 256) → ℝ≥0∞) :
    mean (unif _) F = mean (unif (Fin n → Key)) fun c => mean (unif Key) fun r => F (glue c r) := by
  rw [← mean_unif_prod fun x : (Fin n → Key) × Key => F (glue x.1 x.2)]
  refine (mean_unif_congr (Equiv.ofBijective (fun x : (Fin n → Key) × Key => glue x.1 x.2) ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y e => ?_, ?_⟩)) F).symm
  · have hx := glue_cut x.1 x.2; have hy := glue_cut y.1 y.2
    rw [show glue x.1 x.2 = _ from e] at hx
    exact Prod.ext (funext fun j => List.ofFn_injective ((hx.1 j).symm.trans (hy.1 j))) (List.ofFn_injective (hx.2.symm.trans hy.2))
  · simp only [Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← pow_mul, ← pow_add, Nat.mul_succ]
theorem fresh_coins {β : Type} (f : Fresh Y → PMF β) : (Fresh.law Y).bind f =
    (Fresh.law Y).bind fun R => (unif (Party Y → Key)).bind fun c => (unif Key).bind fun r => f { R with coins := glue c r } :=
  ext_mean fun F => by
    simp only [Fresh.law, mean_bind, mean_bind', mean_pure', mean_const, fun G : Fresh Y → ℝ≥0∞ => fun R : Fresh Y =>
      (mean_glue fun c => G { R with coins := c }).symm]
    refine congrArg _ (funext fun _ => ?_)
    conv_rhs => enter [2, _, 2, _, 2, _, 2, _, 2, _]; rw [← mean_glue fun c => mean (f ⟨_, c, _, _, _, _, _⟩) F]
    iterate 4 (rw [mean_comm]; refine congrArg _ (funext fun _ => ?_))
    exact mean_comm ..

/-! ## The draft -/
variable {z : Joined} {P : List ℕ} {keys keys' : Keys} {pk req : Bytes} {o : DealOut Y.G}
theorem deals_eq {once} (hP : z.admit Y.O g req = .ok P) (hK : sealAll Y.O g P (req.drop g.s.n) (.ofFn R.coins) = .ok keys) (ho : oneTime Y.O z.once = .ok once) :
    deals g κ l R t z req = ask κ l .deal >>= fun o => o.elim (pure (plainly (.gone, none) t)) fun o => ask κ l (.take l) >>= fun _ =>
      let d := drafted g κ l R t z P keys once.1 o; pure (d.2 (Y.O.sign 87 once.2 d.1 (fix 32 ((List.ofFn R.coins).drop (32 * g.s.n))))) := by
  simp only [deals, hP, hK, ho, Bind.bind, Except.bind, pure, Except.pure]
  refine congrArg _ (funext fun o => ?_)
  cases o with
  | none => rfl
  | some o =>
    refine congrArg (Prog.bind (ask κ l (.take l))) (funext fun _ => ?_)
    simp only [drafted]
    split <;> rename_i e <;> rw [e]
theorem drafted_strip (ok : Y.Ok) (hg : g.s = Y.s) (hl : l ∉ Y.C) (ses : z.session = ⟨g.mark, l + 1, shapeOf (Y.sh κ), z.session.sid⟩) (sid : z.session.sid.length = 64)
    (e : keys'.digests = keys.digests ∧ keys'.ciphertexts = keys.ciphertexts ∧ ∀ j : Party Y, keys'.secrets[j.val]! = if j ∈ Y.C then keys.secrets[j.val]! else []) (c u) :
    let d := drafted g κ l { R with coins := c } t z P keys pk o; let d' := drafted g κ l R (strip t) { z with once := u, seeds := veil (Y := Y) z.seeds } P keys' pk o
    d'.1 = d.1 ∧ ∀ σ, d'.2 σ = stripV (d.2 σ) := by
  have me : z.session.me = l + 1 := congrArg Session.me ses
  have sh : z.session.shape = shapeOf (Y.sh κ) := congrArg Session.shape ses
  have rd (j : Party Y) (y) := (leaves_read (g := g) ok κ (sizes ok hg κ).lots ⟨z.session.sid, [], [], y, R.grain j, R.leaf j⟩ l j sid
    (leaves_marked (O := Y.O) (only_leaves _ l j).mono covers_refl) []).1
  have rt (j : Party Y) (A : Bytes → Bytes) : (if j ∈ Y.C then A keys'.secrets[j.val]! else leaves (marked Y.O (Link.leaves ⟨z.session.sid, [], [], keys'.secrets[j.val]!, R.grain j, R.leaf j⟩ l j))
      g z.session.shape (sieve Y.O z.session.sid z.session.me (j.val + 1) keys'.secrets[j.val]!) []) = if j ∈ Y.C then A keys.secrets[j.val]! else
      leaves (marked Y.O (Link.leaves ⟨z.session.sid, [], [], keys.secrets[j.val]!, R.grain j, R.leaf j⟩ l j))
        g z.session.shape (sieve Y.O z.session.sid z.session.me (j.val + 1) keys.secrets[j.val]!) [] :=
    ite_congr rfl (fun c => by rw [e.2.2, if_pos c]) fun _ => by rw [me, sh]; exact (rd j _).trans (rd j keys.secrets[j.val]!).symm
  simp only [drafted, e.1, e.2.1, fun j => rt j fun y => leaves Y.O g z.session.shape (sieve Y.O z.session.sid z.session.me (j.val + 1) y)
    ((pointsIn o j).drop (z.session.shape.low g)), true_and]
  rintro (_ | σ)
  · rfl
  have more : (fun j : Party Y => if j ∉ Y.C then (([], []) : Bytes × Vals) else (keys'.secrets[j.val]!, if g.Streams z.session.me (j + 1) then pointsIn o j else .ofFn (R.stream j))) =
      fun j => if j ∉ Y.C then ([], []) else (keys.secrets[j.val]!, if g.Streams z.session.me (j + 1) then pointsIn o j else .ofFn (R.stream j)) :=
    funext fun j => ite_congr rfl (fun _ => rfl) fun c => by rw [e.2.2, if_pos (not_not.1 c)]
  simp only [more, stripV, stripL, bare, bareLinks, strip]
  have no (i : ℕ) : ¬ (List.replicate g.s.n false)[i]! = true := by by_cases c : i < g.s.n <;> simp [c]
  congr 5
  · refine List.ext_getElem (by simp) fun i h1 _ => ?_
    simp only [List.getElem_ofFn, List.getElem_mapIdx, e.2.2]
    have := fair_iff (Y := Y) ⟨i, by simpa using h1⟩
    split
    · rw [if_neg (fun c => this.1 c ‹_›)]
    · rw [if_pos (this.2 ‹_›)]
  · exact List.ext_getElem (by simp) fun i _ _ => by simp only [List.getElem_mapIdx, no, Bool.false_eq_true, and_false, if_false]
  · refine List.ext_getElem (by simp) fun i _ _ => ?_
    simp only [List.getElem_mapIdx, no, Bool.false_eq_true, false_or, List.getElem_set, me, Nat.add_sub_cancel, e.2.2, if_neg hl, Nat.add_right_cancel_iff]
    split
    · rename_i c; rw [if_pos ⟨c ▸ (fair_iff l).2 hl, c.symm⟩, c]
    · rename_i c; exact (if_neg fun d => c d.2.symm).symm
omit [Lock] in
theorem ite_len (O : Oracles) (c : Prop) [Decidable c] (x y) : (if c then zeros 64 else parcelDig O x y).length = 64 := by
  split <;> simp only [zeros, List.length_replicate, parcelDig, Sharing.bytesG_length]
theorem drafted_some (ok : Y.Ok) (hg : g.s = Y.s) : let d := drafted g κ l R t z P keys pk o
    ∃ (header digests back : Bytes) (sent : Party Y → Bytes) (y : Dealt), d.1 = Nilas.formatted (label "freshet/deal") (headerDig Y.O z.session.sid z.session.me header) ∧
      (∀ σ, (d.2 (some σ)).1 = .dealt y ∧ replyOf (d.2 (some σ)).2.1 = (header ++ pk ++ σ ++ digests) :: back :: .ofFn sent) ∧
      header.length = g.headerLen ∧ header.take 64 = digestsDig Y.O digests ∧ (∀ j : Party Y,
        cut header (128 + 64 * j.val) 64 = (if sent j = [] then zeros 64 else parcelDig Y.O keys.digests[j.val]! (sent j)) ∧
        (sent j ≠ [] → keys.ciphertexts[j.val]! ≠ [] ∧ keys.ciphertexts[j.val]! <+: sent j)) ∧ y.keys = z.keys ∧
      y.lives = g.s.parties.map (fun j => if j ∈ P then cut z.lives (64 * (j - 1)) 64 else zeros 64) ∧ ∀ i : ℕ, y.verdicts[i]! ≠ 2 := by
  have hs : g.s.Ok := hg ▸ ok.size
  have hn : g.s.n = Y.s.n := by rw [hg]
  refine ⟨_, _, _, _, _, rfl, fun σ => ⟨rfl, rfl⟩, ?_, ?_, fun j => ⟨?_, fun c => ?_⟩, rfl, rfl, fun i => ?_⟩
  · have c : ∀ (base : Vals) (n : ℕ) (f : Fq → List Vals) (u : Fq → Vals), (base.flatMap fun z => RangeKeys.Spec.blend (f z) (u z) 0 n).length = n * base.length :=
      fun base n f u => (Refine.RangeKeys.Bridge.flatMap_cut base _ fun _ => blend_length ..).1
    simp only [List.length_append, digestsDig, backDig, Sharing.bytesG_length, pack_length, atBases, c, (Sharing.lowBase_facts hs _).2, (Sharing.highBase_facts hs _).2]
    rw [flatten_length (m := 64) _ fun j => ite_len ..,
      flatten_length (m := 48) _ fun j => by split <;> simp only [zeros, List.length_replicate, root, Sharing.bytesG_length], ← hn]
    rfl
  · simp only [List.append_assoc]; exact List.take_left' (Sharing.bytesG_length ..)
  · rw [List.append_assoc, List.append_assoc, cut, ← List.drop_drop, List.drop_left' (by simp only [List.length_append, digestsDig, backDig, Sharing.bytesG_length]), ← cut,
      Spares.cut_append _ _ (by
        rw [flatten_length (m := 64) _ fun j => ite_len ..]
        exact Spares.room 64 j.isLt)]
    exact cut_flatten _ (fun j => ite_len ..) j
  · revert c
    split
    · exact fun c => (c rfl).elim
    · rename_i d
      refine fun _ => ⟨fun b => d (.inl b), ?_⟩
      split
      exacts [List.prefix_rfl, List.prefix_append ..]
  · dsimp only
    by_cases c : i < g.s.n
    · rw [getElem!_pos _ _ (by simpa using c), List.getElem_set]; split
      · decide
      · rw [List.getElem_replicate]; decide
    · rw [getElem!_neg _ _ (by simpa using c)]; decide

/-- With no forged join and no clash, each admitted honest party joined this session and made the shown key. -/
theorem true_keys (h : Rel T a k s t m) (hg : s.group = some grp) (ses : SessionRel (groupOf Y a grp) κ l (t.notes κ l) z.session)
    (full : (t.notes κ l).seeds ≠ []) (none : forgedJoin (groupOf Y a grp) t z req = none) (unmet : Unmet (groupOf Y a grp) s.notes l z req)
    (e : z.admit Y.O (groupOf Y a grp) req = .ok P) {j : Party Y} (hj : j ∉ Y.C) (mem : j.val + 1 ∈ P) :
    (t.notes κ j).seeds ≠ [] ∧ shownKey (groupOf Y a grp) req P (j + 1) = Y.O.kemKey (t.notes κ j).seeds[l.val]! := by
  obtain ⟨e1, e2⟩ := Joins.trueKeys h hg ses full none unmet P (by rw [e]; rfl) j hj mem
  rw [h.notes] at e1 e2
  refine ⟨?_, Eq.trans ?_ e2⟩
  swap
  · simp only [shownKey, shownJoin, cut, List.drop_drop, List.drop_take, List.take_take, Nat.add_assoc]
    rw [min_eq_left (by unfold Group.shownJoinLen; omega)]
  have sid : z.session.sid = (t.notes κ l).sid := congrArg Session.sid ses
  have signed : (j, stringOf (groupOf Y a grp) (j + 1) (joinBody Y.O z.session.sid (j + 1)
      ((shownJoin (groupOf Y a grp) req P j).take (64 * (groupOf Y a grp).s.n)))) ∈ t.signed := by
    by_contra c
    simp only [forgedJoin, e, Except.toOption, Option.getD_some] at none
    exact List.find?_eq_none.1 (Option.map_eq_none_iff.1 none) j (List.mem_finRange j) (@decide_eq_true _ (_) ⟨hj, mem, c⟩)
  have body {u v : Bytes} (q : stringOf (groupOf Y a grp) (j + 1) u = stringOf (groupOf Y a grp) (j + 1) v) : u = v := by
    unfold stringOf Nilas.formatted Members.message at q
    exact List.append_cancel_left (List.append_cancel_left q)
  rcases Frame.signedAt h hg signed ⟨joinBody Y.O z.session.sid (j + 1) _, by
      simp only [stringOf, Members.message, (h.group grp hg).2.1]; rfl, .inl rfl⟩ with
    ⟨κ', made, q⟩ | ⟨_, -, -, q⟩ | ⟨_, _, _, _, _, _, -, -, -, -, -, -, q⟩
  · rw [h.notes] at unmet
    obtain ⟨u1, -⟩ := unmet P (by rw [e]; rfl) j hj mem κ' made
    obtain ⟨n1, l1⟩ := (Frame.facts h hg κ).named l full
    obtain ⟨n2, l2⟩ := (Frame.facts h hg κ').named j made
    have same := not_not.1 fun c => u1 ⟨c, List.append_cancel_left (body q)⟩
    rw [List.append_assoc, List.append_assoc] at same
    obtain rfl : κ = κ' := h.single _ _ _ n1 (by rw [← sid, (List.append_inj same (by rw [sid, l1, l2])).1]; exact n2)
    exact made
  · cases (List.cons.inj (body q)).1
  · cases (List.cons.inj (body q)).1
theorem unmet_of (nf : ¬ Faulty Y.O L) {N} (ls : Listed g L N) {rq : Slice U8} (ask : asked g (N κ) κ l (.joined z) (.deal rq) ⊆ L) : Unmet g N l z (bytes rq.val) := by
  intro P hP j hj _ κ' _ _ made
  have a (e) (he : e ∈ _) : e ∈ L := ask (List.mem_flatMap.2 ⟨j, List.mem_finRange j, he⟩)
  simp only [Option.mem_def.1 hP, Option.getD_some] at a
  have o := (ls κ' j).2 made
  exact ⟨fun c => c.1 (Prod.mk.inj (same_of nf (a _ List.mem_cons_self) (o (List.mem_append_right _ List.mem_cons_self)) c.2)).2,
    fun c => c.1 (Prod.mk.inj (same_of nf (a _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (o (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨l, List.mem_finRange l, rfl⟩)))) c.2)).2⟩

theorem sealAll_wraps (h : Rel T a k s t m) (hg : s.group = some grp) (H : Holds (groupOf Y a grp) L lv t v)
    (true : ∀ j : Party Y, j ∉ Y.C → j.val + 1 ∈ P → (t.notes κ j).seeds ≠ [] ∧ shownKey (groupOf Y a grp) req P (j + 1) = Y.O.kemKey (t.notes κ j).seeds[l.val]!)
    (sub : P ⊆ Y.s.parties) (c r) : let g := groupOf Y a grp
    let y := v.wraps κ l (fun j => if j.val + 1 ∈ P then some (shownKey g req P (j + 1)) else none) c
    (∀ j : Party Y, j.val + 1 ∉ P → y j = some ([], .ofFn (c j))) ∧ sealAll Y.O g P (req.drop g.s.n) (.ofFn (glue c r)) = if ∃ j, y j = none then .error .Malformed else
      .ok ⟨g.s.parties.map fun j => if j ∈ P then keyDig Y.O (shownKey g req P j) else zeros 64, .ofFn fun j => ((y j).getD ([], [])).1, .ofFn fun j => ((y j).getD ([], [])).2⟩ := by
  intro g y
  have ey (j : Party Y) : y j = if j.val + 1 ∈ P then Y.O.encaps (shownKey g req P (j + 1)) (.ofFn (c j)) else some ([], .ofFn (c j)) := by
    simp only [y, Vault.wraps]
    split
    · by_cases d : j ∈ Y.C
      · simp only [d, Option.bind_some, if_true, Option.elim_some]
      · obtain ⟨n, e⟩ := true j d ‹_›
        simp only [d, Option.bind_some, if_false, H.seeds, if_neg n, Option.map_some, Option.elim_some, g, e]
    · rfl
  refine ⟨fun j c => by rw [ey, if_neg c], ?_⟩
  have cc (j : Party Y) : cut (List.ofFn (glue c r)) (32 * (j.val + 1 - 1)) 32 = .ofFn (c j) := (glue_cut c r).1 j
  unfold sealAll
  dsimp only
  refine (ite_not ..).symm.trans (ite_congr (propext ⟨fun n => ?_, fun ⟨j, e⟩ n => ?_⟩) (fun _ => rfl) fun _ => ?_)
  · by_contra d
    refine n fun i hi => ?_
    obtain ⟨j, rfl⟩ : ∃ j : Party Y, i = j + 1 := by have := Freshet.mem_parties.1 (sub hi); exact ⟨⟨i - 1, by omega⟩, by dsimp only; omega⟩
    rw [cc]
    exact Option.isSome_iff_ne_none.2 fun e => d ⟨j, by rw [ey, if_pos hi]; exact e⟩
  · rw [ey] at e
    split at e
    · have := n _ ‹_›
      rw [cc] at this; exact absurd (this.symm.trans (congrArg Option.isSome e)) nofun
    · cases e
  · simp only [Deal.parties_map (g := g) rfl, cc, ey]
    congr 2 <;> refine congrArg List.ofFn (funext fun j => ?_) <;> split <;> rfl
omit [Lock] in
theorem _root_.Common.Coupled.of_forall' {α β γ : Type} {S : α → β → Prop} {p : PMF γ} {f : γ → α} {b : β} (h : ∀ x, S (f x) b) :
    Coupled S 1 0 (p.bind fun x => PMF.pure (f x)) (PMF.pure b) := fun F F' h1 hF => by
    rw [one_mul, add_zero, mean_pure, mean_bind]
    exact mean_le _ fun u _ => by rw [mean_pure]; exact hF _ _ (h u)
theorem meets_ended (H : Holds g L lv t v) {rq R' r m'} (hx : t.hall.proc κ l = .joined z) (same : v'.onces = v.onces ∧ v'.seeds = v.seeds ∧ v'.tried = v.tried ∧
      v'.tagged = v.tagged ∧ v'.sealed = v.sealed) (none : ∀ i, (t.notes κ l).links i = none) (sent : (∀ κ' j, (κ', j) ≠ (κ, l) → v'.sent κ' j = v.sent κ' j) ∧
      (¬ v'.Broken → ∀ y ∈ v'.sent κ l, ∀ m ∉ Y.C, ∀ z ∈ y.2 m, ∀ x ∈ v.tried, x ∉ hidden Y.O y.1 (l + 1) (m + 1) z)) :
    Meets g L κ l t v (.joined z) (.deal rq) R R' (plainly (.gone, r) t, m') ((plainly (.gone, r) (strip t), m'), v') := by
  by_cases b : v'.Broken
  · exact .inl b
  have un : ¬ (v.sent κ l).isSome := fun c => by have := (H.sent κ l).2 c; rw [hx] at this; simp [rank] at this
  refine .inr (.inr ⟨same.2.2.1, trivial, (if_pos trivial).mpr ⟨rfl, by rintro ⟨_, _, _, _, _, ⟨⟩⟩, fun L' s _ => ⟨lv, (H.mono s).later (x := .gone) rfl rfl b
    ⟨same.1, same.2.1, same.2.2.1⟩ (by rw [hx]; simp [rank]) (fun _ => by rw [hx]; nofun) ⟨rfl, fun _ => id, fun _ => id, fun _ => rfl, fun _ _ => id⟩ trivial
    ⟨fun κ' j c => sent.1 κ' j (c.resolve_right un), fun _ => by simp [rank], sent.2 b, fun i e he => by cases (none i).symm.trans he⟩
    (fun e c => .inl (same.2.2.2.1 ▸ c)) fun e c => .inl (same.2.2.2.2 ▸ c)⟩, same.2.2.1, early_same (by simp only [Frame.relayed, plainly, Notes.after, update_eq_self])⟩⟩)
theorem drawn_deal (h : Rel T a k s t m) (hg : s.group = some grp) (hl : l ∉ Y.C) (H : Holds (groupOf Y a grp) L lv t v) (nf : ¬ Faulty Y.O L)
    (ls : Listed (groupOf Y a grp) L t.notes) {rq} (hx : t.hall.proc κ l = .joined z) (ask' : asked (groupOf Y a grp) (t.notes κ) κ l (.joined z) (.deal rq) ⊆ L) :
    Drawn T a k m (groupOf Y a grp) L t v κ l (.joined z) (.deal rq) := by
  obtain ⟨ses, -, sid, un⟩ := joined_facts h hg hl hx
  have none (i) : (t.notes κ l).links i = none := Option.map_eq_none_iff.1 (un i)
  have loc := H.loc κ l
  rw [hx] at loc
  obtain ⟨⟨lives, zk, kk, ot, found⟩, full⟩ := loc
  replace full := full nofun
  have unsent : v.sent κ l = .none := Option.not_isSome_iff_eq_none.1 fun c => by have := (H.sent κ l).2 c; rw [hx] at this; simp [rank] at this
  have still : (∀ κ' j, (κ', j) ≠ (κ, l) → v.sent κ' j = v.sent κ' j) ∧ (¬ v.Broken → ∀ y ∈ v.sent κ l, ∀ m ∉ Y.C, ∀ z ∈ y.2 m, ∀ x ∈ v.tried,
    x ∉ hidden Y.O y.1 (l + 1) (m + 1) z) := ⟨fun _ _ _ => rfl, fun _ => H.unhit κ l⟩
  generalize hG : groupOf Y a grp = g at *
  have hs : g.s = Y.s := hG ▸ rfl
  have cv (R) : covers g κ l R (strip t) (stripL (Y := Y) (.joined z)) (.deal rq) = (forgedJoin g t z (bytes rq.val)).elim
    (dealsMasked g κ l R (strip t) { z with once := pkOf Y.O z.once, seeds := veil (Y := Y) z.seeds } (bytes rq.val))
    fun e => pure (plainly (.gone, .none) { strip t with forged := some e }) := rfl
  cases hf : forgedJoin g t z (bytes rq.val) with
  | some e => exact drawn_quiet fun R => by rw [Quiet, cv, serves, hf]; exact Coupled.pure (.inr (.inl ⟨trivial, .inl rfl⟩))
  | none =>
  cases hP : z.admit Y.O g (bytes rq.val) with
  | error e =>
    have hm : Joined.admit Y.O g { z with once := pkOf Y.O z.once, seeds := veil (Y := Y) z.seeds } (bytes rq.val) = _ := hP
    refine drawn_quiet fun R => ?_
    rw [Quiet, cv, serves, hf, Option.elim_none, Option.elim_none, dealsMasked, deals, hm, hP]
    exact Coupled.pure (meets_ended H hx ⟨rfl, rfl, rfl, rfl, rfl⟩ none still)
  | ok P =>
  have hm : Joined.admit Y.O g { z with once := pkOf Y.O z.once, seeds := veil (Y := Y) z.seeds } (bytes rq.val) = _ := hP
  subst hG
  have true := fun j => true_keys (j := j) h hg ses full hf (unmet_of nf (h.notes ▸ ls) (h.notes ▸ ask')) hP
  have sub : P ⊆ Y.s.parties := by
    obtain ⟨_, -, hP⟩ := Run.ok_of_bind hP
    dsimp only at hP
    split_ifs at hP
    cases hP; exact List.filter_subset_self _
  rw [Drawn, fresh_coins]
  refine ((Coupled.refl _).bind fun R _ e => ?_).mono (fun _ _ r => r) (one_mul 1).le (add_zero 0).le
  rw [← e, cv, hf, Option.elim_none, dealsMasked, hm]
  dsimp only
  rw [above_bind, above_keep, vault, if_neg (by rw [H.seeds, if_neg full, unsent]; simp [hl]), Fix.map, Fix.sample, PMF.map_comp, PMF.bind_map, PMF.map_bind]
  refine ((Coupled.refl _).bind fun c _ e => ?_).mono (fun _ _ r => r) (one_mul 1).le (add_zero 0).le
  subst e
  have sw := fun r => sealAll_wraps (κ := κ) (l := l) (req := bytes rq.val) h hg H true sub c r
  dsimp only [Function.comp] at sw ⊢
  obtain ⟨y, hy⟩ : ∃ y, v.wraps κ l (fun j => if j.val + 1 ∈ P then some (shownKey (groupOf Y a grp) (bytes rq.val) P (j + 1)) else .none) c = y := ⟨_, rfl⟩
  simp only [hy] at sw ⊢
  obtain ⟨v₁, hv⟩ : ∃ v₁, v.sends κ l z.session.sid (fun j => if j.val + 1 ∈ P then some (shownKey (groupOf Y a grp) (bytes rq.val) P (j + 1)) else .none) y = v₁ := ⟨_, rfl⟩
  simp only [hv]
  have same : v₁.onces = v.onces ∧ v₁.seeds = v.seeds ∧ v₁.tried = v.tried ∧ v₁.tagged = v.tagged ∧ v₁.sealed = v.sealed := hv ▸ ⟨rfl, rfl, rfl, rfl, rfl⟩
  have own : v₁.sent κ l = some (z.session.sid, fun j => (y j).map (·.2)) := hv ▸ update_at ..
  have fresh (b : ¬ v₁.named) (j) (u) (hu : u ∈ y j) (x) (hx : x ∈ v.tried) :
      x ∉ (hidden Y.O z.session.sid (l + 1) (j + 1) u.2).take (if j ∈ Y.C then 1 else 3) := fun c => b (hv ▸ .inr ⟨j, u, hu, x, hx, c⟩)
  have sent : (∀ κ' j, (κ', j) ≠ (κ, l) → v₁.sent κ' j = v.sent κ' j) ∧ (¬ v₁.Broken → ∀ y ∈ v₁.sent κ l, ∀ m ∉ Y.C, ∀ z ∈ y.2 m, ∀ x ∈ v.tried,
      x ∉ hidden Y.O y.1 (l + 1) (m + 1) z) := ⟨fun _ _ c => hv ▸ update_away _ _ c, fun b u hu j hj e he x hx => by
    cases own.symm.trans hu
    obtain ⟨u, hu, rfl⟩ := Option.mem_map.1 he
    have := fresh (fun c => b (.inr (.inr (.inr (.inl c))))) j u hu x hx
    rwa [if_neg hj] at this⟩
  have sv (R) : serves (groupOf Y a grp) κ l R t (.joined z) (.deal rq) = deals (groupOf Y a grp) κ l R t z (bytes rq.val) := by rw [serves, hf]; rfl
  simp only [sv, Option.map_eq_none_iff]
  by_cases bad : ∃ j, y j = .none
  · rw [if_pos bad, above_pure, PMF.pure_map]
    have e (r) : deals (groupOf Y a grp) κ l { R with coins := glue c r } t z (bytes rq.val) = pure (plainly (.gone, some (.error .Malformed)) t) := by
      have := (sw r).2
      rw [if_pos bad] at this
      simp only [deals, hP, this, Bind.bind, Except.bind]
    simp only [e, below_pure, PMF.pure_map]
    exact Coupled.of_forall' fun r => meets_ended H hx same none sent
  simp only [if_neg bad] at sw ⊢
  simp only [fun r => deals_eq (κ := κ) (l := l) (t := t) (R := { R with coins := glue c r }) hP (sw r).2 ot, below_bind, above_bind, above_up, PMF.map_bind, PMF.bind_map]
  rw [PMF.bind_comm]
  refine ((Coupled.refl _).bind fun ⟨o, m₁⟩ _ e => ?_).mono (fun _ _ r => r) (one_mul 1).le (add_zero 0).le
  subst e
  cases o with
  | none =>
    simp only [Option.elim_none, below_pure, above_pure, PMF.pure_map, Function.comp]
    exact Coupled.of_forall' fun r => meets_ended H hx same none sent
  | some o =>
  simp only [Option.elim_some, Function.comp, below_bind, above_bind, above_up, PMF.map_bind, PMF.bind_map]
  rw [PMF.bind_comm]
  refine ((Coupled.refl _).bind fun ⟨_, m₂⟩ _ e => ?_).mono (fun _ _ r => r) (one_mul 1).le (add_zero 0).le
  subst e
  simp only [Function.comp, below_pure, above_map, PMF.map_comp, PMF.pure_map]
  rw [hy, show pkOf Y.O z.once = kk.1 by rw [pkOf, ot]; rfl, above_keep, vault, Fix.map, Fix.sample, PMF.map_comp, PMF.map_comp, ← PMF.bind_pure_comp]
  refine ((Coupled.refl _).bind fun r _ e => Coupled.pure ?_).mono (fun _ _ r => r) (one_mul 1).le (add_zero 0).le
  subst e
  obtain ⟨absent, sa⟩ := sw r
  generalize hk : (⟨_, List.ofFn fun j => ((y j).getD ([], [])).1, List.ofFn fun j => ((y j).getD ([], [])).2⟩ : Keys) = keys at sa ⊢
  generalize hk' : (⟨_, List.ofFn fun j => (((y j).map fun z => (z.1, if j ∈ Y.C then z.2 else [])).getD ([], [])).1, _⟩ : Keys) = keys'
  have some' (j) : ∃ u, y j = some u ∧ keys.ciphertexts[j.val]! = u.1 ∧ keys.secrets[j.val]! = u.2 := by
    obtain ⟨u, e⟩ := Option.ne_none_iff_exists'.1 fun c => bad ⟨j, c⟩
    exact ⟨u, e, by simp only [← hk, ofFn_get, e, Option.getD_some, and_self]⟩
  have sz : z.session.sid = (t.notes κ l).sid := congrArg Session.sid ses
  have me : z.session.me = l + 1 := congrArg Session.me ses
  obtain ⟨d1, d2⟩ := drafted_strip (g := groupOf Y a grp) (κ := κ) (R := R) (t := t) (z := z) (P := P) (keys := keys) (keys' := keys') (pk := kk.1) (o := o) h.ok rfl hl (sz ▸ ses) (sz ▸ sid)
    ⟨by rw [← hk, ← hk'], by rw [← hk, ← hk']; exact congrArg List.ofFn (funext fun j => by cases y j <;> rfl), fun j => by
      obtain ⟨u, e, -, e'⟩ := some' j
      simp only [e', ← hk', ofFn_get, e, Option.map_some, Option.getD_some]⟩ (glue c r) kk.1
  simp only [Function.comp, d1, d2, same.1, found, Option.bind_some, show List.drop (32 * (groupOf Y a grp).s.n) _ = _ from (glue_cut c r).2, fix_ofFn]
  obtain ⟨hd, dg, bk, snt, x', e1, e2, l1, l2, l3, l4, l5, l6⟩ := drafted_some (g := groupOf Y a grp) (κ := κ) (l := l) (R := { R with coins := glue c r }) (t := t) (z := z)
    (P := P) (keys := keys) (pk := kk.1) (o := o) h.ok rfl
  cases hσ : Y.O.sign 87 kk.2 (drafted (groupOf Y a grp) κ l { R with coins := glue c r } t z P keys kk.1 o).1 r with
  | none => exact meets_ended (v' := { v₁ with onces := v.onces }) H hx ⟨rfl, same.2⟩ none sent
  | some σ =>
  generalize (drafted (groupOf Y a grp) κ l { R with coins := glue c r } t z P keys kk.1 o).2 (some σ) = sv, e2 σ = e2 at e2 ⊢
  obtain ⟨e2, e3⟩ := e2
  by_cases b : v₁.Broken
  · exact .inl b
  have Lg := h.ok.lengths
  have o1 : (kk.1 ++ σ).length = 7219 := by
    unfold oneTime at ot
    split at ot <;> cases ot
    rw [List.length_append, (Lg.once _ _ ‹_›).1, Lg.full _ _ _ (Lg.once _ _ ‹_›).2 _ hσ]
  have tk : (hd ++ kk.1 ++ σ ++ dg).take (groupOf Y a grp).headerLen = hd := by rw [List.append_assoc, List.append_assoc, List.take_left' l1]
  generalize hn : (t.notes κ l).after (groupOf Y a grp) l { R with coins := glue c r } sv.2.2.2.1 (.joined z) (.deal rq) sv.1 (replyOf sv.2.1) = n
  have nt : (relayed (groupOf Y a grp) κ l { R with coins := glue c r } t (.joined z) (.deal rq) sv).notes = update t.notes κ (update (t.notes κ) l n) := hn ▸ rfl
  rw [e2, e3] at hn
  simp only [Notes.after, List.getElem!_cons_zero, List.getElem!_cons_succ, ofFn_get, secretsOf, hP, Bind.bind, Except.bind, sa, Except.toOption, Option.map_some,
    Option.getD_some] at hn
  have sd (j : Party Y) : (update (t.notes κ) l n j).seeds = (t.notes κ j).seeds := by
    by_cases c : j = l
    · rw [c, update_self, ← hn]
    · rw [update_of_ne c]
  refine .inr (.inr ⟨same.2.2.1, trivial, (if_pos trivial).mpr ⟨rfl, fun _ => ⟨rfl, rfl, rfl⟩, fun L' s _ => ⟨lv, (H.mono s).later (x := sv.1) rfl nt b
    ⟨rfl, same.2.1, same.2.2.1⟩ (by rw [hx, e2]; simp [rank]) (fun _ => by rw [hx]; nofun)
    (hn ▸ ⟨rfl, List.subset_append_right .., fun _ => id, fun _ => rfl, fun i e he => by cases (none i).symm.trans he⟩) ?_
    ⟨fun κ' j c => sent.1 κ' j (c.resolve_right (by rw [unsent]; nofun)), fun _ => by rw [e2]; simp [rank], sent.2 b, fun j e he => ?_⟩
    (fun e c => .inl (same.2.2.2.1 ▸ c)) fun e c => ?_⟩, same.2.2.1, fun κ' j i e he c => ?_⟩⟩)
  · rw [e2]
    refine ⟨by rw [l4, zk, Notes.keys, Notes.keys, sd], fun j hj => ⟨l6 _, ?_⟩⟩
    rw [l5, Deal.parties_map rfl, ofFn_get, sd]
    split
    · exact .inr ⟨(true j hj ‹_›).1, by rw [lives, Nat.add_sub_cancel]⟩
    · exact .inl rfl
  · obtain ⟨u, yu, cu, su⟩ := some' j
    obtain rfl := Option.some.inj ((congrFun (congrArg Notes.links hn) j).trans he)
    refine ⟨⟨_, own, sz, by simp only [yu, su, Option.map_some]⟩, fun i => by rw [update_self, ← hn]; exact ⟨_, rfl, rfl⟩, by rw [update_self, ← hn]; exact List.subset_append_left ..,
      ?_, fun hj => ?_⟩
    · dsimp only
      rw [List.append_assoc hd, List.append_assoc hd, ← List.drop_drop, List.drop_left' l1, List.drop_left' o1, List.take_append_of_le_length (by
        rw [l1]; unfold Group.headerLen Group.scoresAt Group.rootsAt; omega), l2]
    dsimp only
    rw [tk, (l3 j).1, sd]
    split
    · exact .inl rfl
    obtain ⟨ne, w, pre⟩ := (l3 j).2 ‹_›
    have mem : j.val + 1 ∈ P := by
      by_contra c
      cases yu.symm.trans (absent j c)
      exact ne cu
    obtain ⟨js, key⟩ := true j hj mem
    refine .inr ⟨js, by rw [← hk, Deal.parties_map rfl, ofFn_get, if_pos mem, key], ?_⟩
    have enc : Y.O.encaps (Y.O.kemKey (t.notes κ j).seeds[l.val]!) (.ofFn (c j)) = some u := by
      rw [← yu, ← hy, Vault.wraps, if_pos mem, H.seeds, if_neg js]; simp only [Option.bind_some, if_neg hj, Option.map_some, Option.elim_some]
    rw [← pre, cu, su, List.take_left' (Lg.encaps _ _ u enc).1]
    by_contra c
    exact b (.inr (.inr (.inl (hv ▸ .inr ⟨j, hj, by simp only [if_pos mem]; rfl, _, by rw [H.seeds, if_neg js]; rfl, u, yu, c⟩))))
  · refine (List.mem_cons.1 c).symm.imp (same.2.2.2.2 ▸ id) fun c => ⟨_, by rw [← hn]; rfl, ?_⟩
    rw [c, e1, sealedText, tk, me, sz]
  · rw [nt] at he
    by_cases d : (κ', j) = (κ, l)
    · cases d
      obtain ⟨u, yu, -, su⟩ := some' i
      rw [update_at] at he
      obtain rfl := Option.some.inj ((congrFun (congrArg Notes.links hn) i).trans he)
      refine fun x => fresh (fun c => b (.inr (.inr (.inr (.inl c))))) i u yu _ x ?_
      rw [su, sz]; split <;> exact List.mem_cons_self
    · rw [update_away _ _ d, c] at he; cases he

end Refine.Freshet.Whole.Links

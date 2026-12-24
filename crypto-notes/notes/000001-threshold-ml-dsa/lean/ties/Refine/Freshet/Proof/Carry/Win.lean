import Refine.Freshet.Proof.Carry.Rel
import Refine.Freshet.Proof.Game.Win
/-! # The card and the finalization at the end of a run -/
noncomputable section
namespace Refine.Freshet.Whole.Win
open Aeneas Aeneas.Std Aeneas.Std.WP Common Rust freshet Spec Prepare Classical Function MeasureTheory
open Refine.Nilas (label bodyBytes padBytes byteList)
open Refine.Nilas.Code (value sigOf keyOf)
open Refine.RangeKeys (Wide A32 A64)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack seedBytes lagrange points blend inner subVals addVals)
open _root_.Freshet
open _root_.Freshet.Dealing (Point DealOut)
open scoped ENNReal
variable [Lock] {Y : Setting}

/-! ## Terms, views and keys -/

theorem shape_eq (ok : Y.Ok) (κ : Fin Y.U) : (shapeOf (Y.sh κ)).views = Y.K * Y.row.L ∧ (shapeOf (Y.sh κ)).span = Y.row.L :=
  ⟨congrArg Shape.views (ok.shapes κ).2.1, congrArg Shape.span (ok.shapes κ).2.1⟩
theorem terms_ok (ok : Y.Ok) (κ : Fin Y.U) {keys : Bytes} (h : keys.length = 1952 * Y.K) : ((shapeOf (Y.sh κ)).terms keys).Ok Y.s := by
  obtain ⟨⟨⟨n, hn⟩, h1, h2, -⟩, -⟩ := ok.shapes κ
  obtain ⟨e1, e2⟩ := shape_eq ok κ
  have count : ((shapeOf (Y.sh κ)).terms keys).count = Y.K := by
    rw [Terms.count, Shape.terms, h, Nat.mul_div_cancel_left _ (by norm_num)]
  have hL := ok.keys.2
  refine ⟨List.length_pos_iff.2 h1, h2, ?_, by rw [count]; exact h⟩
  rw [count]
  refine hn.trans (congrArg _ ?_)
  rw [(keyCount_ok hn).2.2.2.2.1, e1, e2, show Y.K * Y.row.L + Y.row.L - 1 = Y.row.L - 1 + Y.row.L * Y.K by rw [mul_comm]; omega,
    Nat.add_mul_div_left _ _ hL, Nat.div_eq_of_lt (by omega), zero_add]
omit [Lock] in
theorem placed {τ : Terms} {M : Bytes} {p : ℕ} (h : τ.viewOf M >>= τ.place = .ok p) : M[8]!.val = τ.note.length ∧
    cut M 9 τ.note.length = τ.note ∧ p = numberAt M 0 8 - τ.first ∧ p < τ.views := by
  unfold Terms.viewOf at h
  split at h
  · cases h
  · rename_i c
    change τ.place _ = _ at h
    unfold Terms.place at h
    split at h
    · cases h
    · obtain rfl := Except.ok.inj h
      exact ⟨by tauto, by tauto, rfl, by omega⟩
/-- The place of a message under the terms of a session is its view in the model. -/
theorem view_eq (ok : Y.Ok) (κ : Fin Y.U) {keys M : Bytes} {p : ℕ}
    (h : ((shapeOf (Y.sh κ)).terms keys).viewOf M >>= ((shapeOf (Y.sh κ)).terms keys).place = .ok p) : Y.view M = p ∧ p < Y.K * Y.row.L := by
  have ex : ∃ e : Fin Y.U × ℕ, let τ := (shapeOf (Y.sh e.1)).terms []; τ.viewOf M >>= τ.place = .ok e.2 := ⟨(κ, p), h⟩
  obtain ⟨a1, a2, a3, a4⟩ := placed h
  obtain ⟨b1, b2, b3, -⟩ := placed ex.choose_spec
  refine ⟨?_, (shape_eq ok κ).1 ▸ a4⟩
  rw [Setting.view, dif_pos ex, b3, a3]
  have : (shapeOf (Y.sh ex.choose.1)).note = (shapeOf (Y.sh κ)).note := by
    change _ = (shapeOf (Y.sh κ)).note.length at a1
    change _ = (shapeOf (Y.sh ex.choose.1)).note.length at b1
    change cut M 9 (shapeOf (Y.sh κ)).note.length = (shapeOf (Y.sh κ)).note at a2
    change cut M 9 (shapeOf (Y.sh ex.choose.1)).note.length = (shapeOf (Y.sh ex.choose.1)).note at b2
    rw [← a2, ← b2, ← a1, ← b1]
  exact congrArg _ ((ok.shapes κ).2.2 _ this)
omit [Lock] in
theorem keyAt_flatten {n : ℕ} (f : Fin n → Bytes) (h : ∀ c, (f c).length = 1952) (c : Fin n) : keyAt (List.ofFn f).flatten c = f c := by
  induction n with
  | zero => exact c.elim0
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    refine Fin.cases ?_ (fun c => ?_) c
    · simp [keyAt, cut, h]
    · rw [← ih (fun i => f i.succ) (fun _ => h _) c, keyAt, keyAt, cut, cut, Fin.val_succ, Nat.mul_succ, Nat.add_comm, ← List.drop_drop,
        List.drop_left' (h 0)]
omit [Lock] in
theorem length_flatten {n : ℕ} (f : Fin n → Bytes) (h : ∀ c, (f c).length = 1952) : (List.ofFn f).flatten.length = 1952 * n := by
  simp [List.length_flatten, List.map_ofFn, Function.comp_def, h, List.sum_ofFn, mul_comm]
theorem keyOf_encode (a : Rho × Mat) (u : Vec 6 Fq) : keyOf (based Y a).mat (PK.of a u).encode = PK.of a u := by
  obtain ⟨e1, e2⟩ := PK.encode_inj (Fips204.encode_toPK (PK.of a u).length_encode
    (Vector.replicate 6 (Vector.replicate 5 (Vector.replicate 256 0))))
  have e : fix 32 (PK.of a u).encode = a.1 := e1
  rw [keyOf, e, show (based Y a).mat a.1 = a.2 from if_pos rfl]
  exact congrArg (PK.mk a.1 a.2) e2
/-- The corrupt parties and one more, with a corrupt one first. -/
theorem exists_who (ok : Y.Ok) {j : Party Y} (hj : j ∉ Y.C) :
    ∃ who : Fin Y.G.D ↪ Party Y, who 0 ≠ j ∧ ∀ i, i ∈ Set.range who ↔ i = j ∨ i ∈ Y.C := by
  have hf : 1 ≤ Y.s.f := by have := ok.size.1; unfold Spec.Setting.f; omega
  let e := Y.C.orderEmbOfFin ok.corrupt
  have mem (i) : e i ∈ Y.C := Finset.orderEmbOfFin_mem _ _ i
  let w : Fin (Y.s.f + 1) → Party Y := Fin.snoc (α := fun _ => Party Y) e j
  have inj : Injective w := Fin.snoc_injective_of_injective e.injective fun ⟨i, hi⟩ => hj (hi ▸ mem i)
  refine ⟨⟨w, inj⟩, fun c => hj ?_, fun i => ?_⟩
  · have : w (Fin.castSucc ⟨0, hf⟩) = j := c
    rw [← this]; simp only [w, Fin.snoc_castSucc]; exact mem _
  · change i ∈ Set.range w ↔ _
    rw [Fin.range_snoc, Finset.range_orderEmbOfFin, Set.mem_insert_iff, Finset.mem_coe]
theorem honest_signer (ok : Y.Ok) {who : List ℕ} (hr : Y.s.Rising who) (hl : Y.s.f < who.length) :
    ∃ j : Party Y, j ∉ Y.C ∧ j.val + 1 ∈ who := by
  by_contra hn
  have sub : who.toFinset ⊆ Y.C.image fun j => j.val + 1 := fun p hp => by
    have hp := List.mem_toFinset.1 hp
    obtain ⟨h1, h2⟩ := hr.2 p hp
    have e : p - 1 + 1 = p := by omega
    refine Finset.mem_image.2 ⟨⟨p - 1, by omega⟩, ?_, e⟩
    by_contra c
    exact hn ⟨_, c, e.symm ▸ hp⟩
  have := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [List.toFinset_card_of_nodup (hr.1.imp ne_of_lt), ok.corrupt] at this
  omega
omit [Lock] in
theorem stringOf_inj {g : Group} {j : ℕ} {b b' : Bytes} (h : stringOf g j b = stringOf g j b') : b = b' := by
  unfold stringOf Nilas.formatted Members.message at h
  exact List.append_cancel_left (List.append_cancel_left h)

/-! ## The end of the reduction's run -/

def closing (a : Rho × Mat) (E : Fin Y.G.D ↪ Party Y) (o : Code.Output) (t : Kept Y) : Below Y (Dealing.Forgery Y.G × Kept Y) :=
  let M := bytes o.M.val; let fin := bytes o.fin.val; let card := bytes o.card.val
  let out pk τ who v : Dealing.Forgery Y.G := ⟨pk, τ, who, v, M, fix 48 fin, sigOf (fin.drop 48)⟩
  let failed := out (PK.of a 0) [] E fun _ => none
  match t.members, readCard Y.s card with
  | some m, .ok (c, e) => if t.Stopped then pure (failed, t) else
    let list := card.drop e
    let t := { t with forged := forgedIn (Y.group m a) t list ((signers Y.s o.count.val list).getD []) fun _ => vouchBody m c.tab c.terms }
    match t.vouched.find? (·.2.2 = c.tab ++ c.terms.bytes), chosen fun k : Fin Y.K => k.val = Y.view M / Y.row.L ∧ c.Takes Formed M fin with
    | some (κ, j, _), some k => match chosen fun who : Fin Y.G.D ↪ Party Y => who 0 ≠ j ∧ ∀ i, i ∈ Set.range who ↔ i = j ∨ i ∈ Y.C with
      | some who => do
        let pk := PK.of a (t.keys κ j k); let τ := c.tab ++ zeros k
        let σ ← move (.sign j (pk.encode ++ τ))
        pure (out pk τ who fun n => if who n = j then σ.join else none, t)
      | none => pure (failed, t)
    | _, _ => pure (failed, t)
  | _, _ => pure (failed, t)
theorem finish_eq (a pub E) (A : Adversary Y) :
    finish a pub E A = (A (a, pub)).serve (relay a pub) .start >>= fun r => closing a E r.1 r.2 := rfl
variable {T : Y.Table} {a : Rho × Mat} {k : Pairs Y} {s : State Y} {t : Kept Y} {m : Dealing.State Y.G} {E : Fin Y.G.D ↪ Party Y} {o : Code.Output}
theorem closing_stopped (h : t.Stopped) : ∀ r ∈ (below T a k (closing a E o t) m).support, r.1.2.Stopped := by
  intro r hr
  unfold closing at hr
  dsimp only at hr
  split at hr
  · rw [if_pos h, below_pure, PMF.mem_support_pure_iff] at hr; exact hr ▸ h
  · rw [below_pure, PMF.mem_support_pure_iff] at hr; exact hr ▸ h
omit [Lock] in
theorem chosen_some {α : Type} {p : α → Prop} (h : ∃ x, p x) : ∃ x, chosen p = some x ∧ p x := ⟨_, dif_pos h, h.choose_spec⟩
/-- A vouch that an honest party signed under the note of a session is among the noted ones. -/
theorem vouched_of_signed {grp} (h : Rel T a k s t m) (hg : s.group = some grp) {j : Party Y} {c : Carded} (h64 : c.tab.length = 64)
    (note : ∃ κ, c.terms.note = (shapeOf (Y.sh κ)).note)
    (hs : (j, stringOf (groupOf Y a grp) (j + 1) (vouchBody (membersOf grp.members) c.tab c.terms)) ∈ t.signed) :
    ∃ e ∈ t.vouched, e.2.2 = c.tab ++ c.terms.bytes := by
  obtain ⟨-, frame, hash, -, -, -, -, -, sg⟩ := h.group grp hg
  obtain ⟨κ, note⟩ := note
  change (membersOf grp.members).hash.length = 64 at hash
  change (membersOf grp.members).frame = _ at frame
  rcases sg j _ hs ⟨vouchBody (membersOf grp.members) c.tab c.terms, by
      simp only [stringOf, Members.message, groupOf, Setting.group, frame], .inr (.inr ⟨rfl, κ, by
        rw [vouchBody, List.drop_left' (by simp [hash, h64]), Terms.bytes, note]
        simp only [List.append_assoc, List.prefix_append_right_inj, List.prefix_append]⟩)⟩ with ⟨b, -, e⟩ | ⟨e, he, -, c⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, e⟩
  · have := congrArg List.head? (stringOf_inj e)
    simp [vouchBody, joinBody] at this
  · refine ⟨e, he, ?_⟩
    have := stringOf_inj c
    simp only [vouchBody, List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq, true_and, groupOf, Setting.group,
      List.append_cancel_left_eq] at this
    exact this.symm
  · have := congrArg List.head? (stringOf_inj e)
    simp [vouchBody, statement] at this
theorem fixed_accepts (pk : PK) (M : Bytes) (σ : Sig) : Common.fixed T (accepts (fun x => Dealing.read (G := Y.G) (.h x)) 55 pk M σ) =
    Common.fixed (fun x => (T (.h x) : Out)) (accepts call 55 pk M σ) := rfl
/-- The model's judge takes a finalization under a vouched key with too few votes. -/
theorem judged_true {grp} (h : Rel T a k s t m) (hg : s.group = some grp) {κ j b} (he : (κ, j, b) ∈ t.vouched) {c : Carded} (hc : c.terms.Ok Y.s)
    (h64 : c.tab.length = 64) (hb : b = c.tab ++ c.terms.bytes) {M fin : Bytes} (takes : c.Takes (Accepts T a) M fin)
    (few : (Finset.univ.filter fun i => i ∉ Y.C ∧ (i, c.terms.keyFor (Y.view M), M) ∈ s.finals).card < Y.s.n - 2 * Y.s.f) :
    Y.view M / Y.row.L < Y.K ∧ ∀ n : Fin Y.K, n.val = Y.view M / Y.row.L → let pk := PK.of a (t.keys κ j n); let τ := c.tab ++ zeros n
      m.MaySign j (pk.encode ++ τ) ∧ ∀ (who : Fin Y.G.D ↪ Party Y) t', (∀ i, i ∈ Set.range who ↔ i = j ∨ i ∈ Y.C) →
        Common.fixed T (judged ⟨a, k, ⟨pk, τ, who, fun i => if who i = j then some (pk.encode ++ τ) else none, M, fix 48 fin, sigOf (fin.drop 48)⟩,
          t', m⟩) = PMF.pure True := by
  obtain ⟨hj, ⟨tab, e, vouched⟩, -⟩ := h.vouched.2.2 _ he
  dsimp only at hj e vouched
  obtain ⟨e1, e2⟩ := List.append_inj (hb.symm.trans e) (by rw [h64, List.length_ofFn])
  have terms := Code.terms_inj h.ok.size hc (terms_ok h.ok κ (length_flatten _ fun _ => PK.length_encode _)) e2
  obtain ⟨p, hp, len, -, -, acc⟩ := takes
  rw [terms] at hp
  obtain ⟨rfl, lt⟩ := view_eq h.ok κ hp
  refine ⟨(Nat.div_lt_iff_lt_mul h.ok.keys.2).2 lt, fun n hn => ⟨⟨hj, .inl (e1 ▸ vouched n)⟩, fun who t' hw => ?_⟩⟩
  have key : c.terms.keyFor (Y.view M) = (PK.of a (t.keys κ j n)).encode := by
    rw [terms, Terms.keyFor, show ((shapeOf (Y.sh κ)).terms _).span = Y.row.L from (shape_eq h.ok κ).2, ← hn]
    exact keyAt_flatten _ (fun _ => PK.length_encode _) n
  rw [key] at acc few
  rw [keyOf_encode] at acc
  have msg : Core.formatted (fix 48 fin) M = Nilas.formatted [] (fin.take 48 ++ M) := by
    rw [Core.formatted, Refine.Nilas.ofFn_fix_le 48 _ (by omega)]; rfl
  rw [judged, Fix.map, Dealing.passes, Fix.then (Fix.each_pure fun i => rfl), Fix.then ((fixed_accepts ..).trans (msg ▸ acc)), Fix.pure,
    PMF.pure_map]
  refine congrArg _ (eq_true ⟨⟨fun i hi => if_pos (((hw _).1 ⟨i, rfl⟩).resolve_right hi), ?_, fun _ => rfl, trivial⟩, lt_of_le_of_lt ?_ few⟩)
  · change _ = ((c.tab ++ zeros n).drop 64).length
    rw [List.drop_left' h64, ← hn]; simp [zeros]
  · refine Finset.card_le_card fun i hi => ?_
    obtain ⟨hi, κ', v, u, -, h1, h2, h3⟩ := (Finset.mem_filter.1 hi).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hi, ?_⟩
    have := ((h.group grp hg).2.2.2.2.2.2.2.1 κ').finals i v M u h3 h1
    rwa [h2] at this
/-- A win on the code ends in a noted forgery, or the model's judge takes it. -/
theorem wins (h : Rel T a k s t m) (win : Forged T a o s) (hidden : ¬ s.found) : ∀ r ∈ (below T a k (closing a E o t) m).support,
    r.1.2.Stopped ∨ Common.fixed T (judged ⟨a, k, r.1.1, r.1.2, r.2⟩) = PMF.pure True := by
  obtain ⟨short, grp, hg, win⟩ := win.resolve_left fun c => c.elim h.whole fun c => c.elim h.fair fun c => c.elim h.once fun c => c.elim hidden h.truly
  obtain ⟨y, er, hr⟩ := spec_imp_exists (((@cards (based Y a) Y.s (Y.X (based Y a)) grp.setting
    ⟨h.ok.wide, runs_based h.ok a, (h.group grp hg).1.setting⟩).1 o.card short).2 grp.members o.count (h.group grp hg).2.2.2.1)
  rw [Refine.Nilas.Code.value_ok er] at win
  rcases y with c | e
  swap
  · exact win.elim
  have members : t.members = some (membersOf grp.members) := by rw [← h.members, Option.mem_def.1 hg]; rfl
  obtain ⟨check, good⟩ := hr
  unfold checkCard at check
  cases read : readCard Y.s (bytes o.card.val) with
  | error _ => rw [read] at check; cases check
  | ok y =>
    obtain ⟨c', e⟩ := y
    rw [read] at check
    change (if _ then _ else _) = _ at check
    split at check
    swap
    · cases check
    rename_i pass
    obtain rfl : c' = cardedOf c := Except.ok.inj check
    obtain ⟨who, hwho, many, signed⟩ := pass
    have h64 : (cardedOf c).tab.length = 64 := by simp [cardedOf]
    intro r hr
    simp only [closing, members, read, if_neg h.running, Option.mem_def.1 hwho, Option.getD_some] at hr
    cases hf : forgedIn (Y.group (membersOf grp.members) a) t ((bytes o.card.val).drop e) who
        fun _ => vouchBody (membersOf grp.members) (cardedOf c).tab (cardedOf c).terms with
    | some f =>
      rw [hf] at hr
      refine .inl (.inl ?_)
      split at hr
      · split at hr
        · rw [below_bind, PMF.mem_support_bind_iff] at hr
          obtain ⟨_, -, hr⟩ := hr
          rw [below_pure, PMF.mem_support_pure_iff] at hr; exact hr ▸ rfl
        · rw [below_pure, PMF.mem_support_pure_iff] at hr; exact hr ▸ rfl
      · rw [below_pure, PMF.mem_support_pure_iff] at hr; exact hr ▸ rfl
    | none =>
      obtain ⟨rising, len, -⟩ := signers_some (Option.mem_def.1 hwho)
      obtain ⟨j, hj, mem⟩ := honest_signer h.ok rising (len ▸ many)
      have lt := List.idxOf_lt_length_of_mem mem
      have sg := signed _ (len ▸ lt)
      rw [getElem!_pos who _ lt, List.getElem_idxOf] at sg
      have none := hf
      rw [forgedIn, Option.map_eq_none_iff, List.find?_eq_none] at none
      have hs := none j (List.mem_finRange j)
      simp only [decide_eq_true_eq, not_and, not_not] at hs
      obtain ⟨x, hx, ex⟩ := vouched_of_signed h hg h64 win.1 (hs hj mem sg)
      obtain ⟨takes, few⟩ := win.2.resolve_left fun d => d (h.vouched.1 ▸ List.mem_map.2 ⟨x, hx, ex⟩)
      obtain ⟨⟨κ, i, b⟩, found⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome
        (p := fun e : Fin Y.U × Party Y × Bytes => decide (e.2.2 = (cardedOf c).tab ++ (cardedOf c).terms.bytes))).2 ⟨x, hx, decide_eq_true ex⟩)
      have he := List.mem_of_find?_eq_some found
      obtain ⟨lt, judge⟩ := judged_true h hg he good.1 h64 (by simpa using List.find?_some found) takes few
      obtain ⟨n, hn, en, -⟩ := chosen_some (p := fun n : Fin Y.K => n.val = Y.view (bytes o.M.val) / Y.row.L ∧
        (cardedOf c).Takes Formed (bytes o.M.val) (bytes o.fin.val)) ⟨⟨_, lt⟩, rfl, takes.imp fun _ d => ⟨d.1, d.2.1, d.2.2.1, d.2.2.2.1⟩⟩
      obtain ⟨w, hw, -, ew⟩ := chosen_some (exists_who h.ok (h.vouched.2.2 _ he).1)
      obtain ⟨may, judge⟩ := judge n en
      simp only [found, hn, hw] at hr
      rw [below_bind, below_move, Dealing.host, if_pos may] at hr
      change r ∈ (PMF.bind (PMF.pure _) _).support at hr
      rw [PMF.pure_bind, below_pure, PMF.mem_support_pure_iff] at hr
      exact .inr (hr ▸ judge w _ ew)

end Refine.Freshet.Whole.Win

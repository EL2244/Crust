import Aggregate.Trees.Proof.Core.Main
import Aggregate.Trees.Proof.Descent
import Aggregate.Trees.Proof.MiddleRules
open Aggregate.Iop.ClaimFold Aggregate.Iop.Fidelity.Paths Aggregate.Iop.Fidelity.Shown Aggregate.Iop.Fields

/-! # A native run of the middle verifier is an accepted run of the game -/

noncomputable section
namespace Aggregate.Tree
open Classical Finset Aggregate.Iop Aggregate.Iop.Oracle Aggregate.Iop.WalkGame Aggregate.Iop.Events Aggregate.Tree.Rec Aggregate.Descent
open Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fidelity.Shown
open Aggregate.Iop.Fidelity.Built (asked chainOf cell)
open Aggregate.Iop.Fidelity.OneMessage (wordAt)
open Aggregate.Iop.Fields (K E4)

/-! ## Short transcripts -/

theorem calls_le {s tag} {m : Mach K} (h : Reach limbs s tag m) : ∀ r ∈ m.log, r.length ≤ r.flatten.length + 1 := by
  have call {m : Mach K} (ih : ∀ r ∈ m.log, r.length ≤ r.flatten.length + 1) (hp : m.pend ≠ [] ∨ m.log = []) :
      ∀ r ∈ (m.call limbs).log, r.length ≤ r.flatten.length + 1 := by
    intro r hr
    simp only [Mach.call] at hr
    split_ifs at hr
    · exact (List.mem_cons.1 hr).elim (fun e => by simp [e]) (ih r)
    · rcases List.mem_cons.1 hr with rfl | hr
      · cases e : m.log with
        | nil => simp
        | cons a l =>
          have := ih a (by simp [e])
          have := List.length_pos_iff.2 (hp.resolve_right (by simp [e]))
          simp only [List.headD_cons, List.length_cons, List.flatten_cons, List.length_append]
          omega
      · exact ih r (List.mem_of_mem_tail hr)
  induction h with
  | init => simp [Mach.init]
  | @absorb m w _ ih =>
    unfold Mach.absorb
    split_ifs with e
    · exact call ih (.inl fun z => by simp [z] at e)
    · exact ih
  | call _ hp ih => exact call ih (.inl hp)
  | @squeeze m n ws m' r hs ih =>
    unfold Mach.squeeze at hs
    dsimp only at hs
    split_ifs at hs with a b <;> obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
    · exact call ih (b.imp List.length_pos_iff.1 fun e => (r.inv.fresh e).1)
    all_goals exact ih

/-- Each round that has ended holds at most B words. -/
def Below (B : ℕ) (m : Mach K) : Prop := ∀ r ∈ m.ended, r.flatten.length ≤ B
theorem below_squeeze {s tag B n ws} {m m' : Mach K} (h : Reach limbs s tag m) (hs : m.squeeze limbs n = some (ws, m'))
    (hb : Below B m) (hl : m.since.length ≤ B) : Reach limbs s tag m' ∧ Below B m' ∧ m'.since = [] := by
  obtain ⟨r, older, p, e1, e2, -, -, -, -, -, e3⟩ := ((rounds_chain K Q limbs s tag).1 m h).2.2.2.2.2.2 n ws m' hs
  refine ⟨h.squeeze hs, ?_, e2⟩
  unfold Below
  split_ifs at e3
  · rw [e3.1]; exact hb
  · rw [e1, e3.1]
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [← e3.2.1] at hl
      simpa [List.length_flatten, List.sum_reverse] using hl
    · exact hb x hx
theorem below_squeezes {s tag B} : ∀ {l : List ℕ} {ws} {m m' : Mach K}, Reach limbs s tag m →
    squeezes limbs l m = some (ws, m') → Below B m → m.since.length ≤ B →
    Reach limbs s tag m' ∧ Below B m' ∧ m'.since.length ≤ m.since.length
  | [], _, _, _, h, hs, hb, _ => by obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hs); exact ⟨h, hb, le_rfl⟩
  | n :: l, _, _, _, h, hs, hb, hl => by
    simp only [squeezes, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs
    obtain ⟨⟨a, m₀⟩, e₁, ⟨b, m₂⟩, e₂, e⟩ := hs
    obtain ⟨-, rfl⟩ := Prod.mk.inj e
    obtain ⟨r, b', z⟩ := below_squeeze h e₁ hb hl
    obtain ⟨r', b'', z'⟩ := below_squeezes r e₂ b' (by simp [z])
    exact ⟨r', b'', z'.trans (by simp [z])⟩
theorem below_run {s tag B} {Row S : Type} {e : Trees K Row} {p : Iop Row S} {ss m out m'} (h : RunsQ limbs e p ss m out m') :
    Reach limbs s tag m → Below B m → m.since.length + total ss ≤ B → Below B m' := by
  have fed {m ws m'} (f : Fed limbs s tag m ws m') (r : Reach limbs s tag m) (b : Below B m) :
      Reach limbs s tag m' ∧ Below B m' ∧ m'.since.length = m.since.length + ws.length :=
    let ⟨a, b', c, _⟩ := f r; ⟨a, by unfold Below; rw [b']; exact b, by rw [c, List.length_append]⟩
  induction h with
  | ret => exact fun _ b _ => b
  | skip ws hl _ ih | msg ws hl _ ih =>
    intro r b t
    obtain ⟨x, y, z⟩ := fed (fed_absorbs rounds_chain _ _ hl) r b
    exact ih x y (by rw [total] at t; omega)
  | cap hl _ ih =>
    intro r b t
    obtain ⟨x, y, z⟩ := fed (fed_digests rounds_chain _ hl) r b
    exact ih x y (by rw [total] at t; omega)
  | more hs _ ih =>
    intro r b t
    obtain ⟨x, y, z⟩ := below_squeeze r hs b (by omega)
    exact ih x y (by simp only [total] at t; simp only [z, List.length_nil]; omega)
  | draw hs _ ih =>
    intro r b t
    obtain ⟨x, y, z⟩ := below_squeezes r hs b (by omega)
    exact ih x y (by simp only [total] at t; omega)
  | read _ _ ih => exact ih

/-! ## The two trees -/

variable {c : Size} {tag : K} {G : Game sorts} {D : Compressed.DB (Cell sorts) sorts.Val} {salt : sorts.Salt}

theorem tree_cases {j : ℕ} {t} (ht : (c.trees tag)[j]? = some t) : t.first = 0 ∧ t.capLog = 7 ∧ t.leafLab = (tag, 1) ∧
    t.nodeLab = (tag, 2) ∧ (∀ a ∈ t.steps, a = 1) ∧ (j = 0 ∧ t.round = 0 ∨ j = 1 ∧ t.round = c.second.1) := by
  rcases j with _ | _ | j <;> simp only [Size.trees, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
    List.getElem?_nil, reduceCtorEq] at ht <;> subst ht <;> simp
theorem descend (h0 : 0 < c.second.1) {j x : ℕ} {t} (ht : (c.trees tag)[j]? = some t) (hx : x / 2 ^ t.steps.sum < 2 ^ t.capLog)
    (pre : List ℕ) : ∀ rest, t.steps = pre ++ rest → ∃ p, locate (c.trees tag) p = some (j, rest, x / 2 ^ rest.sum) := by
  induction pre using List.reverseRecOn with
  | nil =>
    intro rest hs
    obtain rfl : t.steps = rest := hs
    refine ⟨.cap t.round (x / 2 ^ t.steps.sum), ?_⟩
    obtain ⟨a1, a2, -, -, -, a3⟩ := tree_cases ht
    cases hl : locate (c.trees tag) (.cap t.round (x / 2 ^ t.steps.sum)) with
    | none =>
      rw [locate, Option.map_eq_none_iff, List.find?_eq_none] at hl
      exact absurd (by simp [a1, hx]) (hl (t, j) (List.mem_zipIdx_iff_getElem?.2 ht))
    | some y =>
      obtain ⟨j', rest, i⟩ := y
      obtain ⟨t', ht', hr, h1, h2, rfl, rfl⟩ := locate_cap hl
      obtain ⟨b1, -, -, -, -, b3⟩ := tree_cases ht'
      obtain rfl : j = j' := by omega
      obtain rfl := Option.some.inj (ht.symm.trans ht')
      simp [a1]
  | append_singleton pre a ih =>
    intro rest hs
    obtain ⟨p, hp⟩ := ih (a :: rest) (by simpa using hs)
    refine ⟨.kid p (x / 2 ^ rest.sum % 2 ^ a), ?_⟩
    simp only [locate, hp, Option.bind_some, Nat.mod_lt _ (Nat.two_pow_pos a), if_true, div_cons, Nat.div_add_mod]

theorem rows_hashed {os : List (Opening K)} {top : ℕ → ℕ → sorts.Dig} (hst : ¬ G.system.ST D) {ch : Chain sorts}
    (hp : ∀ o ∈ os, ∃ t ∈ (c.trees tag)[o.tree]?, Shown.Path G D ch.start.salt t (top o.tree) o)
    (hshape : ∀ p, G.shape ch.start p = shapeAt 7 (c.trees tag) p) (hlen : ∀ w, G.len w = w.1.length)
    (hkids : ∀ w, G.kids w = (digests w.1).take 4)
    (hcap : ∀ o ∈ os, ∀ t ∈ (c.trees tag)[o.tree]?, ∀ e < 128, ∃ pre ∈ ch.prefixes,
      pre.round = t.round ∧ (G.caps pre)[e]? = some (top o.tree e)) : Hashed G D ch (table (c.trees tag) os) := by
  intro p ws hw
  obtain ⟨o, ho, rest, hl, rfl⟩ := (table_iff hst hp).1 hw
  obtain ⟨t, ht, h⟩ := hp o ho
  obtain ⟨t', ht', -, pre, hpre, hdep, -⟩ := locate_tree hl
  obtain rfl := Option.some.inj (ht.symm.trans ht')
  obtain ⟨hlt, hnode, v, hv, h1, h2⟩ := h.2.2 pre rest hpre
  obtain ⟨f1, f2, -, -, f3, -⟩ := tree_cases ht
  refine ⟨G.dig v, ⟨_, v, ?_, hv, rfl⟩, ?_⟩
  · rw [hshape, hlen, input_val hlt, shapeAt, hl, Option.bind_some, ht', Option.map_some]
    cases rest with
    | nil => simp [inp, h.1]
    | cons a r => simp [hnode a r rfl, -List.length_cons]
  cases p with
  | cap r e =>
    obtain ⟨t', ht'', hr, a1, a2, a3, a4⟩ := locate_cap hl
    obtain rfl := Option.some.inj (ht.symm.trans ht'')
    rw [f1, f2] at a2
    obtain ⟨pre', m, b1, b2⟩ := hcap o ho t ht e (by omega)
    refine ⟨pre', m, b1.trans hr, ?_⟩
    rw [b2, h1 (List.length_eq_zero_iff.1 hdep), a4, f1, Nat.sub_zero]
  | kid p' k =>
    obtain ⟨a, i₀, hp', hk, hi⟩ := locate_kid hl
    obtain ⟨t', ht'', -, pre', hpre', -⟩ := locate_tree hp'
    obtain rfl := Option.some.inj (ht.symm.trans ht'')
    have e : pre = pre' ++ [a] := List.append_cancel_right (bs := rest) (by simpa using hpre.symm.trans hpre')
    have e1 : i₀ = o.x / 2 ^ (a :: rest).sum := by
      rw [div_cons, hi, Nat.mul_add_div (Nat.two_pow_pos a), Nat.div_eq_of_lt hk, Nat.add_zero]
    have e2 : o.x / 2 ^ rest.sum % 2 ^ a = k := by rw [hi, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
    obtain ⟨hlt', hnode', -⟩ := h.2.2 pre' (a :: rest) hpre'
    obtain rfl : a = 1 := f3 a (by simp [hpre'])
    refine ⟨_, (table_iff hst hp).2 ⟨o, ho, 1 :: rest, e1 ▸ hp', rfl⟩, ?_⟩
    rw [hkids, input_val hlt', h2 pre' 1 e, e2, List.getElem?_take_of_lt (by omega), digests,
      hnode' 1 rest rfl, List.getElem?_map, List.getElem?_range (by omega)]
    rfl

theorem kid_length {node : List K → ℕ → K} {top : ℕ → K} : ∀ {n x cur kids},
    ClimbsBy node top (List.replicate n 1) x cur kids → ∀ w ∈ kids, w.length = 14
  | 0, _, _, [], _ => by simp
  | _ + 1, _, _, _ :: _, h => by simpa using ⟨h.1, kid_length h.2.2⟩

/-- A climbed row is a path. Tree number 1 stands for both trees, since both caps are sent in one order. -/
theorem path_mid {s : ℕ → K} (hs : ∀ i < 7, s i = wide salt i) (hG : ∀ v i, G.dig v i = v.2 (Fin.castLE (by norm_num) i))
    {n k : ℕ} {t : WalkGame.Shape sorts} {cap : List K} {o : Opening K} (hl : t.leafLab = label n 1) (hn : t.nodeLab = label n 2)
    (h7 : t.capLog = 7) (hk : t.steps = List.replicate k 1) (hc : cap.length = 7 * 128) (hr : o.row.length = t.rowLen)
    (short : t.rowLen < 2 ^ 24) (h : Paths.Opens limbs s (Fields.word n) 1 2 (List.replicate k 1) (capOrder (digestsOf 128 cap))
      o.x o.row o.kids) (hA : Agrees limbs D (cell salt n 1 o.row) ∧ ∀ w ∈ o.kids, Agrees limbs D (cell salt n 2 w)) :
    Shown.Path G D salt t (fun e => Shown.digest ((Ran.entries 1 cap).getD e []) 0) o :=
  path_of (X := limbs) (o := { o with tree := 1 }) (c := ⟨Inner.pins8, Inner.Tables.tabs8, ∅, 0, [], 0, 0, 0, n, 0, 0, 1, 2⟩) hs hG hl hn
    (by show 1 < _; norm_num) (by show 2 < _; norm_num)
    ⟨by rw [h7]; exact hc, hr, by
      rw [hk, List.reverse_replicate, Ran.entries, hc]; exact h⟩
    ⟨hr ▸ short, hA.1⟩ fun w hw => ⟨by rw [kid_length h.2 w hw]; norm_num, hA.2 w hw⟩

/-! ## The run -/

theorem said_eq {rs : List (List (List K))} (hc : rs.reverse.map (fun r => r.reverse.map List.length) = c.cuts) {r a}
    (ha : rs.reverse[r]? = some a) {m : sorts.Msg} (hm : m.1 = a.map Shown.fill) : c.said r m = a.reverse.flatten := by
  obtain ⟨l, e⟩ := List.getElem?_eq_some_iff.1 ha
  rw [Size.said, ← hc, ← List.map_drop, List.drop_eq_getElem_cons l, e, hm, List.map_cons, ← List.map_reverse, unfill_filled]

theorem shape_started {s s' tag tag'} {w w' cap cap' : List K} (hw : w.length = w'.length) (hc : cap.length = cap'.length) :
    Shown.shape (Ran.started limbs s tag w cap) = Shown.shape (Ran.started limbs s' tag' w' cap') := by
  rw [Ran.started, Ran.started, hc]
  exact shape_digests limbs limbs (shape_all limbs limbs (m := Mach.init limbs s tag) (m' := Mach.init limbs s' tag') rfl hw) _ hc

attribute [local irreducible] Core.steps Rec.Size.cuts Rec.Size.second in
theorem run_shown (hF : Core.FollowsStmt) (hc : c ∈ sizes) {Ms pub P v more} {π : MiddleRun} (len : π.words.length = c.kind.len)
    (ran : Core.CoreRan limbs embAlg (Core.pinned c) (saltIn pub) π.words P v π.run)
    (true' : ((Core.pinned c).system π.run.code Ms π.words).sys.tabLam 0 (P.getD · 0) = v) :
    let G := middleGame c Ms; let R := asked limbs (childCalls pub π ++ more); let ch := childChain pub π
    G.system.ST R ∨ systemOf c Ms ch.start = (Core.pinned c).system π.run.code Ms π.words ∧
      ∃ opened, G.Accepted R ⟨ch, [], default, opened⟩ := by
  intro G R ch
  by_cases hst : G.system.ST R
  · exact .inl hst
  right
  obtain ⟨⟨n1, n2, n3, n4, n5, n6, ⟨n7, n8, n9, n10, -⟩, -⟩, hy⟩ := counts hc
  have snd := sound_more one_pos (Nat.succ_pos _ : 0 < c.first)
    (hF Q limbs Q.limb embAlg (Pinned.tied_unit limbs.U) _ hy).1
  obtain ⟨one, -, -, code, -, -, caps, climbed, run⟩ := ran
  obtain ⟨words, t, fold⟩ := π
  dsimp only at *
  set n := numbers words 1
  have tagn : words.getD 1 0 = Fields.word n := (Top.word_num _).1.symm
  rw [tagn] at climbed run
  let s : sorts.Salt := fun i => saltIn pub i
  have hs : ∀ i < 7, saltIn pub i = wide s i := fun i hi => by simp [wide, s, hi]
  have own : ∀ x ∈ childCalls pub ⟨words, t, fold⟩, Agrees limbs R x := fun x hx =>
    Built.agrees_asked (List.mem_append_left _ hx)
  set ts := c.trees (Fields.word n)
  let top (j e : ℕ) : sorts.Dig := Shown.digest ((Ran.entries 1 (t.cap j)).getD e []) 0
  have paths : ∀ o ∈ t.opened, ∃ t' ∈ ts[o.tree]?, Shown.Path G R s t' (top o.tree) o := fun o ho => by
    obtain ⟨a, b, -, d⟩ := climbed o ho
    have A : Agrees limbs R (cell s n 1 o.row) ∧ ∀ w ∈ o.kids, Agrees limbs R (cell s n 2 w) :=
      ⟨own _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨o, ho, List.mem_cons_self⟩)), fun w hw =>
        own _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨o, ho, List.mem_cons_of_mem _ (List.mem_map_of_mem hw)⟩))⟩
    obtain e | e : o.tree = 0 ∨ o.tree = 1 := by omega
    · simp only [e, if_true, n7] at b d ⊢
      exact ⟨_, rfl, path_mid hs (fun _ _ => rfl) rfl rfl rfl rfl (caps 0 (by omega)) b (by show _ < _; dsimp only; omega) d A⟩
    · simp only [e, one_ne_zero, if_false, n8, n9] at b d ⊢
      exact ⟨_, rfl, path_mid hs (fun _ _ => rfl) rfl rfl rfl rfl (caps 1 le_rfl) b (by norm_num) d A⟩
  set w₀ := Fields.word t.code :: words.tail ++ [t.extra] with hw₀
  have lw : w₀.length = c.kind.len + 1 := by
    have := len_eq (c := c)
    simp only [hw₀, List.length_append, List.length_cons, List.length_tail, len, List.length_nil]; omega
  have c0 := caps 0 (by omega)
  obtain ⟨hreach, hend, hsince⟩ := started_ok limbs (saltIn pub) (Fields.word n) w₀ (t.cap 0) (by omega)
  set m₀ := Ran.started limbs (saltIn pub) (Fields.word n) w₀ (t.cap 0)
  have hlen : m₀.since.length = c.first := by rw [hsince, List.length_append, lw, c0]; rfl
  have hne : m₀.since ≠ [] := by rw [hsince]; simp [hw₀]
  let rows := table ts t.opened
  let e : Trees K sorts.Ws := ⟨rowsOf ts rows, fun j x => ∃ p, locate ts p = some (j, [], x) ∧ rows p ≠ none, t.cap⟩
  have hq := run Ms sorts.Ws OneMessage.wordAt e true' rfl fun o ho => by
    obtain ⟨t', ht', h⟩ := paths o ho
    obtain ⟨p, hp⟩ := descend n2 ht' h.2.1 t'.steps [] (by simp)
    have hr : rows p = some (input o.row) := (table_iff hst paths).2 ⟨o, ho, [], hp, rfl⟩
    simp only [List.sum_nil, pow_zero, Nat.div_one] at hp
    refine ⟨⟨p, hp, by simp [hr]⟩, fun i => ?_⟩
    rw [show e.row o.tree o.x = input o.row from rowsOf_eq hp hr, OneMessage.wordAt,
      input_val (l := o.row) (h.2.2 t'.steps [] (by simp)).1]
  obtain ⟨r', w1, a1, a2, -, w2⟩ := Walk.walk_sound K Q _ _ limbs _ _ _ _ _ _ _ _ hreach hend hne (hlen ▸ snd) hq
  replace w1 : t.last.ended.length = Walk.rounds c.steps := (length_cells _ _).symm.trans w1
  have hL : Shown.Lists limbs s (Fields.word n) ch t.last.ended := by
    have b := below_run (B := 2 ^ 15) hq hreach (by simp [Below, hend]) (by rw [hlen]; exact n6.le)
    have sub : ∀ r ∈ t.last.ended, r ∈ t.last.log := fun r hr => by
      unfold Mach.ended at hr
      split_ifs at hr
      exacts [hr, List.mem_of_mem_tail hr]
    show Shown.Lists limbs s _ (Built.chainAt limbs s _ (t.last.ended.headD []) t.last.ended.tail) _
    cases hr : t.last.ended with
    | nil => rw [hr, List.length_nil] at w1; omega
    | cons r older => exact Built.lists_chainAt s _ older r fun a ha => ⟨by
        have := calls_le r' a (sub a (hr ▸ ha)); have := b a (hr ▸ ha); omega, r'.inv.small a (sub a (hr ▸ ha))⟩
  have hA : ∀ x ∈ ch.prefixes, Agrees limbs R x.last := fun x hx => own _ (List.mem_append_left _ (List.mem_map_of_mem hx))
  obtain ⟨c1, c2, c3⟩ := hL.start
  obtain ⟨r₀, hr₀, e₀⟩ := first_round (μ := _) (k := _) hq hreach hend hne (hlen ▸ snd) n5
  have hcuts : t.last.ended.reverse.map (fun r => r.reverse.map List.length) = c.cuts := by
    rw [Size.cuts]
    exact shape_ended (runs_shape hq (shape_started (lw.trans List.length_replicate.symm) (c0.trans List.length_replicate.symm)))
  have msg0 : c.said 0 ch.start.msg = w₀ ++ t.cap 0 := by
    obtain ⟨a, ha, ea⟩ := hL.msg_zero.2
    rw [said_eq hcuts ha ea, ← hsince, ← e₀]
    rw [Option.mem_def, ← List.head?_eq_getElem?, List.head?_reverse, hr₀] at ha
    rw [Option.some.inj ha]
  have num0 : Ran.num ((c.said 0 ch.start.msg).getD 0 0) = t.code := by
    rw [msg0]; exact Shown.num_word (by omega)
  have sys : systemOf c Ms ch.start = (Core.pinned c).system t.code Ms words := by
    have e : 1 :: cut (c.said 0 ch.start.msg) 1 (c.kind.len - 1) = words := by
      rw [msg0, hw₀, ← len]
      obtain _ | ⟨a, l⟩ := words
      · cases one
      · rw [cut, List.tail_cons, List.cons_append, List.cons_append, List.drop_one, List.tail_cons, List.append_assoc,
          List.length_cons, Nat.add_sub_cancel, List.take_left, Option.some.inj one]
    rw [systemOf, num0, e]
  have adm : (middleReading c Ms).admits ch.start := ⟨by rw [msg0, ← hsince, hlen], num0 ▸ code⟩
  have trees : (middleReading c Ms).trees ch.start = ts := congrArg c.trees c2
  rw [ivFs_salt hs, hlen] at a1 a2 w2
  obtain ⟨u, hu, -⟩ := hA ch Lists.mem_prefixes
  refine ⟨sys, rows, ⟨hL.linked hA fun _ => rfl, ⟨adm, by show ch.round < Walk.rounds c.steps; omega⟩,
    ⟨rfl, fun _ _ h => by simp at h⟩, fun _ => ⟨trivial, fun _ h => h.elim⟩, ?_⟩, u, hu, ?_⟩
  · refine rows_hashed hst (c1 ▸ paths) (fun p => (if_pos adm).trans (by rw [trees]; rfl)) (fun _ => rfl) (fun _ => rfl)
      fun o ho t' ht' i hi => ?_
    obtain ⟨-, -, -, -, -, f⟩ := tree_cases ht'
    obtain ⟨pre, m1, m2, m3, a, ha, m4⟩ := hL.msg (r := t'.round) (by omega)
    have cp : cut (c.said t'.round (lastMsg pre)) (if t'.round = 0 then c.kind.len + 1 else c.second.2) 896 = t.cap o.tree := by
      rcases f with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · obtain ⟨a', ha', ea'⟩ := hL.msg_zero.2
        rw [f2] at ha ⊢
        rw [said_eq hcuts ha m4, Option.some.inj (ha.symm.trans ha'), ← said_eq hcuts ha' ea', msg0, if_pos rfl, f1, cut,
          List.drop_left' lw, List.take_of_length_le c0.le]
      · have := w2 _ (n1 ▸ List.mem_singleton_self _)
        rw [← f2, cells_at ha, ← said_eq hcuts ha m4] at this
        rw [if_neg (by omega), f1]
        exact this.symm
    refine ⟨pre, m1, m2, ?_⟩
    show (if (middleReading c Ms).admits pre.start then List.take (entries ((middleReading c Ms).trees pre.start) pre.round)
      ((middleReading c Ms).caps pre.start pre.round (lastMsg pre)) else [])[i]? = _
    have en : entries ts t'.round = 128 := by
      rcases f with ⟨-, f⟩ | ⟨-, f⟩ <;> simp [f, entries, ts, Size.trees, n2.ne, n2.ne']
    have lt : i < (Ran.entries 1 (t.cap o.tree)).length := by
      rw [length_entries, caps _ (climbed o ho).1]; omega
    rw [m3, if_pos adm, trees, m2, en, List.getElem?_take_of_lt hi]
    simp only [middleReading, cp, top]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt]
  · obtain ⟨b1, b2⟩ := reread_walks (readQ (Core.middleQ OneMessage.wordAt ((Core.pinned c).system t.code Ms words) (Core.pinned c))
      c.steps c.first) (Shown.calls limbs (ivFs limbs (wide s) (Fields.word n)) t.last.ended) (rowsOf ts rows) t.last.since
    have ecut : (Shown.calls limbs (ivFs limbs (wide s) (Fields.word n)) t.last.ended).map
        (fun a => a.1.map List.length) = c.cuts :=
      (List.map_map (g := List.map List.length) (f := Prod.fst)).symm.trans (by rw [calls_fst, List.map_map, ← hcuts]; rfl)
    rw [cells_by_calls, List.map_map] at a1 a2
    rw [ecut, ← hL.past hA (middleReading c Ms) (fun _ _ => rfl) (fun _ => rfl) hu] at b1 b2
    replace a1 := b1.trans a1
    replace a2 := fun a (ha : a ∈ _) => a2 a (b2 ▸ ha)
    have eq : (middleReading c Ms).q ch.start [] = reread (readQ (Core.middleQ OneMessage.wordAt
        ((Core.pinned c).system t.code Ms words) (Core.pinned c)) c.steps c.first) c.cuts := by rw [← sys]; rfl
    have er : (middleReading c Ms).rows ch.start (fun p => {a | rows p = some a}) = rowsOf ts rows := by
      rw [← trees]; rfl
    refine ⟨fun _ => [t.last.since], (), ?_, trivial, ?_⟩
    · show FlatQ.ends _ (FlatQ.walk _ _ ((middleReading c Ms).q ch.start [])) _ = _
      rw [eq, er]; exact a1
    · show ∀ a ∈ FlatQ.places _ _ _ ((middleReading c Ms).q ch.start []), ∃ p,
        locate ((middleReading c Ms).trees ch.start) p = _ ∧ _
      rw [eq, er, trees]; exact a2

theorem middle_shown (hF : Core.FollowsStmt) : MiddleShown := by
  intro f hT x π s more c G y R ch shown
  have main : c ∈ sizes → Checked f.entries (x, π) → (parts f.entries).holds π.2 → shown := by
    rintro hc ⟨-, len, -, size, ran⟩ true'
    obtain ⟨-, -, -, t, -, -, L, hL, ok⟩ := hT.1 c hc
    obtain ⟨⟨-, -, -, -, -, -, ⟨-, -, -, -, n1, n2, n3⟩, n4, n5⟩, -⟩ := counts hc
    have stack : L.stack = (20, 19, 4) := by
      simp only [Stack.listOk, Bool.and_eq_true, decide_eq_true_eq] at ok
      rw [ok.1.1.1.1, n4, n5]
    have sum : ((Core.pinned c).system π.1.run.code (f.matrices c) π.1.words).sys.tabLam 0
        ((List.ofFn π.2.2.1).getD · 0) = π.2.2.2 := by
      have key := Stack.key_stmt _ L (narrow (Core.pinned c) π.1.run.code (f.matrices c) π.1.words)
        ((List.ofFn π.2.2.1).getD · 0) hL (by rw [narrow, Files.matrices, hL]; rfl) (by rw [stack, ← n2, ← n3]; rfl) n1
      have t : entrySum 20 19 (f.entries π.2.1) π.2.2.1 = π.2.2.2 := true'
      rw [show π.2.1 = c from size, Files.entries, hL] at t
      refine Eq.trans ?_ (key.trans (Eq.trans ?_ t))
      · simp only [Sys.tabLam, Sys.tab, Sys.lam, narrow, More.Pinned.system, More.System.sys, zero_mul, add_zero, LinearMap.id_apply]
      · have : ∀ a b, a = 20 → b = 19 → entrySum a b (Stack.keyOf L) (fun i => (List.ofFn π.2.2.1).getD i 0) =
            entrySum 20 19 (Stack.keyOf L) π.2.2.1 := by
          rintro _ _ rfl rfl
          exact congrArg _ (funext fun i => by rw [List.getD_eq_getElem _ _ (by simpa using i.2), List.getElem_ofFn])
        exact this _ _ n2 n3
    rcases run_shown (more := more) hF hc len ran sum with h | ⟨sys, opened, acc⟩
    · exact ⟨.inl h, fun D no => (no (.inl h)).elim⟩
    · refine ⟨.inr ⟨opened, acc⟩, fun D no => ?_⟩
      have := not_not.1 fun h => no (.inr (.inr ⟨_, acc, h⟩))
      rw [sys] at this
      exact this
  refine ⟨main, fun j r n acc lv => ?_⟩
  obtain ⟨a, b⟩ := kid_checked acc.1.1 acc.1.2.2.2.1
  exact main b a (acc.2 lv).2

theorem Proof.middleShown : MiddleShown := middle_shown Core.core_follows
theorem Proof.idealMiddle : IdealMiddle := ideal_middle Core.core_follows Core.core_doomed
theorem Proof.middleControls : MiddleControls := fun _ _ => by
  refine ⟨?_, fun _ _ r acc no => Or.inr (Or.inr ⟨r, acc, fun ⟨_, _, h⟩ => no ⟨_, h⟩⟩)⟩
  rintro (⟨_, _, _, _, -, h, -⟩ | ⟨_, _, _, _, -, h, -⟩ | ⟨_, ⟨-, _, h, -⟩, -⟩)
  all_goals cases h

end Aggregate.Tree

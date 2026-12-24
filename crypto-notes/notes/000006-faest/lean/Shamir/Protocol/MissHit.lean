import Shamir.Protocol.MissDefs
import Shamir.Protocol.Basic
import Rep3.Protocol.Miss
import Rep3.Protocol.Paths
import Rep3.Protocol.Check
/-! A check that misses an error has a lucky toss, and two such runs with one past have the same errors. -/
namespace Faest.Shamir.Miss
open Rep3 hiding Proc Trace Net View Seed Protocol Action World Acts Env Setting Simulator joined allJoined
open Rep3.Three (Plan Memory Cell Tosses)
open Rep3.Three.Misses (lucky)
open List (finRange range)
variable {n : Nat} {G : Committee n} {F F' : Full G} {C : Choice n} {P : Program} {D : Nat} {S : Site}

/-- The errors, for the slots that exist. -/
def errs (F : Full G) (Y : Pos) (T : Tosses) : Memory
  | .reshared s slot => if s ≤ Y.p.folds.length ∧ slot ∈ Y.p.slots s then F.errors Y.last Y.q Y.p Y.ps T (.reshared s slot) else 0
  | c => F.errors Y.last Y.q Y.p Y.ps T c

def Hit (C : Choice n) (P : Program) (F : Full G) (S : Site) : Prop := Key C P F S ∧ ¬ F.Coll F.sent ∧ ¬ F.Uncert F.sent ∧
  ∃ i, F.reach F.sent (S.Y.last + 1) i ∧ lucky S.Y.p S.Y.ps S.s ((F.state S.Y.last i).tosses S.Y.q)
    (errs F S.Y ((F.state S.Y.last i).tosses S.Y.q)) ((F.state S.Y.last i).tosses S.Y.q S.s)

theorem honest_of_reach {a r i} (h : F.reach a r i) : F.Honest i := by
  induction r with
  | zero => exact h
  | succ r ih => exact ih h.1

def Operand (c : Cell) : Prop := (∃ t, c = .x t) ∨ (∃ t, c = .y t) ∨ ∃ t, c = .z t

theorem cell_congr {r r' q ps c i} (o : Operand c) (hs : ∀ w, (F'.state r' i).share (.wire w) = (F.state r i).share (.wire w))
    (hp : (F'.state r' i).pub = (F.state r i).pub) : F'.cells r' q ps c i = F.cells r q ps c i := by
  have g : (F'.me r' i).get = (F.me r i).get := by
    funext l p
    simp only [Me.get, Full.me, Full.source, hs, hp]
  funext k
  rcases o with ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩ <;> simp only [Full.cells, Me.memory, g]

theorem worth_eq (h : F'.corrupt = F.corrupt) (x) : F'.worth x = F.worth x := by simp only [Full.worth, Full.H, h]

theorem memory_stable {Y : Pos} {c t} (st : Stable F Y) (o : Operand c) (h1 : Y.b ≤ t) (h2 : t ≤ Y.last) :
    F.memory t Y.q Y.ps c = F.memory Y.b Y.q Y.ps c :=
  congrArg F.worth (funext fun i => cell_congr o (fun _ => st.wire t i _ h1 h2) (st.pub t i h1 h2))

section
variable {path : List (Op n)} {Y : Pos} (c : Chk path Y)
include c

theorem Chk.tk_mono {s t} (h : s < t) (ht : t ≤ Y.f + 1) : Y.tf s < Y.tk (2 * s + 1) ∧ Y.rs s < Y.tk (2 * t) := by
  refine ⟨c.ord1 s (by omega), ?_⟩
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases e : s = t
    · exact e ▸ c.ord2 s (by omega)
    · have := ih (by omega) (by omega)
      have := c.ord1 t (by omega)
      have := c.ord2 t (by omega)
      simp only [Pos.tf, Pos.rs] at *; omega

theorem Chk.b_lt' {s} (hs : s ≤ Y.f + 1) : Y.b < Y.tk (2 * s) := by
  have := c.first
  cases s with
  | zero => exact this
  | succ s => have := c.tk_mono (s := 0) (t := s + 1) (by omega) hs; simp only [Pos.tf, Pos.rs, Nat.mul_zero] at *; omega

theorem Chk.tf_lt {s} (hs : s ≤ Y.f + 1) : Y.tf s < Y.cm := by
  have := c.ord3
  by_cases e : s = Y.f + 1
  · exact e ▸ this
  · have := c.tk_mono (s := s) (t := Y.f + 1) (by omega) (Nat.le_refl _); simp only [Pos.tf, Pos.rs] at *; omega

theorem Chk.rs_lt {s} (hs : s ≤ Y.f) : Y.rs s < Y.cm := by
  have := c.tk_mono (s := s) (t := Y.f + 1) (by omega) (Nat.le_refl _)
  have := c.ord3
  simp only [Pos.tf] at *; omega

theorem Chk.b_le : Y.b ≤ Y.last := by
  have := c.b_lt' (Nat.zero_le _); have := c.tf_lt (Nat.zero_le _); simp only [Pos.tf, Pos.last] at *; omega
end

theorem cm_lt (Y : Pos) : Y.cm < Y.last := by simp only [Pos.last]; omega
theorem tk_lt (Y : Pos) (s) : Y.tk (2 * s) + 1 ≤ Y.tf s := by simp only [Pos.tf]; omega

theorem first_dirty (sf : ShapeFacts F C P) (O : OrderFacts F P F.sent) {i} : ∀ m (a : List Instr), a.length = m → Dirty C P F a →
    F.reach F.sent ((posOf C.settings P.inputs a).last + 1) i → ∃ a, Dirty C P F a ∧ (∀ a', a'.length < a.length → ¬ Dirty C P F a') ∧
      F.reach F.sent ((posOf C.settings P.inputs a).last + 1) i := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro a e d re
    by_cases ex : ∃ a', a'.length < a.length ∧ Dirty C P F a'
    · obtain ⟨a', x, d'⟩ := ex
      have := sf.order a a' d.1 d'.1 x
      have := (sf.chk a d.1).1.b_le
      exact ih _ (e ▸ x) a' rfl d' (O.mono _ _ _ (by omega) re)
    · exact ⟨a, d, fun a' x y => ex ⟨a', x, y⟩, re⟩

theorem hit_of_miss (hv : ValueStep) (ho : OrderStep) (hp : ShapeStep) (g : F.Good C P D)
    (h : F.Miss F.sent ∧ ¬ F.Coll F.sent ∧ ¬ F.Uncert F.sent) : ∃ s ∈ range 7, ∃ S : Site, S.s = s ∧ Hit C P F S := by
  obtain ⟨⟨r, q, p, ps, b, i, e, re, t, ne⟩, nc, nu⟩ := h
  have O := ho n G F C P D F.sent g
  have sf := hp n G F C P D g
  obtain ⟨a, ck, rfl⟩ := sf.verify r q p ps b e
  obtain ⟨c, st⟩ := sf.chk a ck
  obtain ⟨rfl, rfl, rfl, -⟩ := Op.verify.inj (c.ver.symm.trans e)
  rw [memory_stable st (.inr (.inr ⟨_, rfl⟩)) c.b_le (Nat.le_refl _), memory_stable st (.inl ⟨_, rfl⟩) c.b_le (Nat.le_refl _),
    memory_stable st (.inr (.inl ⟨_, rfl⟩)) c.b_le (Nat.le_refl _)] at ne
  obtain ⟨a, d, first, re⟩ := first_dirty sf O _ a rfl ⟨ck, t, ne⟩ re
  obtain ⟨c, st⟩ := sf.chk a d.1
  obtain ⟨t, ne⟩ := d.2
  generalize hY : posOf C.settings P.inputs a = Y at c st re ne
  have ev : F.op Y.last = _ := c.ver
  obtain ⟨-, -, -, go, he, fields, def0⟩ := (hv n G F C P D g).verify F.sent _ Y.q Y.p Y.ps _ i (by rw [ev]; rfl) re.1 nc nu
  have facts := Three.checkStep Y.p Y.ps c.valid
  obtain ⟨s, hs', l⟩ := facts.sound.choose_spec.2.2 _ _ (errs F Y ((F.state Y.last i).tosses Y.q)) go
    ⟨he.operands, he.z, fun s slot x y => by rw [he.reshared s slot x y]; simp only [errs, x, y, and_self, ite_true]⟩
    fields ⟨t, fun z => ne (by
      have z : F.errors Y.last Y.q Y.p Y.ps (fun _ _ => 0) (.z t) = 0 := z
      simp only [Full.errors] at z
      rw [memory_stable st (.inr (.inr ⟨_, rfl⟩)) c.b_le (Nat.le_refl _), memory_stable st (.inl ⟨_, rfl⟩) c.b_le (Nat.le_refl _),
        memory_stable st (.inr (.inl ⟨_, rfl⟩)) c.b_le (Nat.le_refl _)] at z
      grind)⟩ (def0 ev re)
  have few := c.valid.folds
  have l1 := c.tf_lt hs'
  have l2 := cm_lt Y
  have l3 := tk_lt Y s
  refine ⟨s, List.mem_range.2 (by omega), ⟨Y, s, fun t => if t ≤ Y.tk (2 * s) + 1 then (F.state t i).gamma else fun _ _ => 0⟩, rfl,
    ⟨⟨c, hs'⟩, ⟨a, hY.symm, d, first⟩, ⟨i, O.mono _ _ _ (by simp only [Site.r]; omega) re⟩,
    i, honest_of_reach re, fun u _ _ hu _ => (O.mono _ (u + 1) _ (by simp only [Site.r] at hu; omega) re).2.2.1, rfl⟩, nc, nu, i, re, ?_⟩
  rw [lucky, dite_eq_left facts]
  exact l

theorem hash_eq {r i j} (e : F.op r = .compare) (hi : F.Honest i) (hj : F.Honest j) (ok : F.passes r i = true) :
    G.hash (F.state r j).published = G.hash (F.state r i).published := by
  have f : F.forces r i = false := Full.forces_of_not_opening (by rw [e]; rfl) i
  simp only [Full.passes, Me.accepts, e, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
  have := ok.2.2 j (List.mem_finRange j)
  simp only [Full.me_i, Full.inbox_honest hi f, Full.inbox_honest hj f, e, Committee.keys, Me.content] at this
  simp at this
  exact Prod.ext this.1 this.2

/-- In a reshare with a slot, and in a toss with an entry, every member waits for all others. -/
theorem all_reach {a r i j} (re : F.reach a (r + 1) i) (hj : F.Honest j) (k : G.keys (F.op r) j i ≠ []) : F.reach a r j := by
  by_cases e : j = i
  · exact e ▸ re.1
  · have := re.2.2.2 j (by simp [Committee.link, e, k])
    rwa [show F.corrupt j = false from hj] at this

/-- What a run that passes the check without a collision holds at its end. -/
structure Ended (F : Full G) (S : Site) (T : Tosses) : Prop where
  tosses : ∀ j, F.Honest j → (F.state S.Y.last j).tosses S.Y.q = T
  toss : ∀ k, T S.s k = if k < S.Y.p.tossed S.s then F.worth (F.sharing S.r (.toss S.Y.q S.s k)) else 0
  resh : ∀ s slot j, F.Honest j → s ≤ S.Y.p.folds.length → slot ∈ S.Y.p.slots s → F.memory S.Y.last S.Y.q S.Y.ps (.reshared s slot) =
    F.worth (F.sharing (S.Y.rs s) (.reshared S.Y.q s slot)) + (F.inbox (S.Y.rs s) j).total .big (.sum ((S.Y.p.slots s).idxOf slot))

theorem ended (hv : ValueStep) (ho : OrderStep) (g : F.Good C P D) (a : S.At F.path) (st : Stable F S.Y) (nc : ¬ F.Coll F.sent)
    (nu : ¬ F.Uncert F.sent) {i} (re : F.reach F.sent (S.Y.last + 1) i) : Ended F S ((F.state S.Y.last i).tosses S.Y.q) := by
  have O := ho n G F C P D F.sent g
  have V := hv n G F C P D g
  obtain ⟨c, hs'⟩ := a
  have hi := honest_of_reach re
  have ev : F.op S.Y.last = _ := c.ver
  have l1 := c.tf_lt hs'
  have l2 := cm_lt S.Y
  have l3 := tk_lt S.Y S.s
  refine ⟨(V.verify F.sent _ _ _ _ _ i (by rw [ev]; rfl) re.1 nc nu).2.1, fun k => ?_, fun s slot j hj x y => ?_⟩
  · have e : F.op (S.Y.tf S.s) = _ := c.toss _ hs'
    have e0 : F.op S.r = _ := c.toss0 _ hs'
    rw [st.toss S.s S.Y.last i hs' (by omega) (Nat.le_refl _)]
    dsimp only
    have core : (F.op S.r).core = .toss S.Y.q S.Y.p S.s (S.Y.parts (2 * S.s)) := by rw [e0]; split <;> simp [Op.core, *]
    have sec (j k) : F.secret S.r j k = if k < S.Y.p.tossed S.s then F.sharing S.r (.toss S.Y.q S.s k) else fun _ _ => 0 := by
      funext l
      have : (F.me S.r l).secrets j (F.op S.r) = (range (S.Y.p.tossed S.s)).map fun k => (F.state S.r l).share (.toss S.Y.q S.s k) := by
        rw [e0]; split <;> rfl
      simp only [Full.secret, this]
      split
      · next l => simp [l, Full.sharing]
      · next l => simp [List.getD, Nat.le_of_not_lt l]
    have con (j k) : F.Consistent (F.secret S.r j k) := by
      rw [sec]
      split
      · next l =>
        obtain ⟨d, tg, m, mono, fresh, hd, -, ce, mem, -, sv⟩ := st.source S.s k hs' l
        refine Classical.not_not.1 fun no => nu ⟨d + 3, _, _, _, _, i, ce, O.mono _ _ _ (by omega) re, _, mem, fun y => no ?_⟩
        exact y.congr fun j _ => ((sv j).2 S.r (by simp only [Site.r]; omega) l3).trans (sv j).1.symm
      · exact .zero
    split
    · next l =>
      have ri := O.mono _ (S.Y.tf S.s + 1) _ (by omega) re
      rw [← ite_eq_left l (t := F.sharing S.r (.toss S.Y.q S.s k)) (e := fun _ _ => 0), ← sec i k]
      cases pt : S.Y.parts (2 * S.s)
      · have er : S.Y.tf S.s = S.r := by simp [Pos.tf, Site.r, pt]
        rw [er] at ri e ⊢
        rw [pt] at e
        exact g.values_secret (by rw [e]; rfl) (by rw [e]; rfl) (Full.forces_of_not_opening (by rw [e]; rfl) i) (con i) ri.2.2.1 (by rw [e]; exact l)
      · have er : S.Y.tf S.s = S.r + 1 := by simp [Pos.tf, Site.r, pt]
        rw [er] at ri e ⊢
        rw [pt] at e e0
        have all (j) (hj : F.Honest j) : F.passes S.r j = true := (all_reach ri hj (by
          rw [e]
          have := g.laws.planes
          have : 0 < G.groups i (.toss S.Y.q S.Y.p S.s true) := by
            have : 0 < G.scheme.batch := Nat.mul_pos this (Nat.succ_pos _)
            simp only [Committee.groups, Committee.width, Committee.shows, Op.parts, true_or, ite_true]
            exact Nat.div_pos (by omega) this
          intro z
          have z := congrArg List.length z
          simp only [Committee.keys, List.length_flatMap, List.length_map, List.length_finRange, List.map_const', List.length_range,
            List.sum_replicate_nat, List.length_nil] at z
          exact absurd z (Nat.ne_of_gt (Nat.mul_pos ‹_› ‹_›)))).2.2.1
        rw [g.values_parts e0 e rfl (con i) (fun j hj => all j (Full.H_honest hj)) ri.2.2.1 l,
          Full.shown_unforced (Full.forces_of_not_opening (by rw [e0]; rfl) i)]
    · next l => exact G.getD_values_of_le g.laws _ _ _ (by rw [e]; exact Nat.le_of_not_lt l)
  · have re' : F.reach F.sent (S.Y.cm + 1) i := O.mono _ _ _ (by omega) re
    have same (j) (hj : F.Honest j) : (F.state S.Y.cm j).published = (F.state S.Y.cm i).published :=
      Classical.not_not.1 fun ne => nc ⟨_, j, i, c.cmp2, O.barrier _ i j c.cmp2 re' hj, re'.1, ne, hash_eq c.cmp2 hi hj re'.2.2.1⟩
    have w (l) (hl : F.Honest l) := (V.published _ l j hl hj ((same l hl).trans (same j hj).symm)).2 (S.Y.rs s) _ _ _ _ (c.rs_lt x)
      (c.resh s x) _ (List.idxOf_lt_length_of_mem y)
    rw [← g.worth_unit ((F.inbox (S.Y.rs s) j).total .big _), ← Full.worth_add]
    refine g.worth_congr fun l hl => funext fun k => ?_
    rw [← w l hl]
    exact st.resh s slot l k x y

theorem index_unique {α β : Type} {f : α → List β} {l : List α} (nd : (l.flatMap f).Nodup) {x} {d d' : Nat} {u u'} (e : l[d]? = some u) (e' : l[d']? = some u')
    (h : x ∈ f u) (h' : x ∈ f u') : d = d' := by
  induction l generalizing d d' with
  | nil => cases e
  | cons a l ih =>
    rw [List.flatMap_cons, List.nodup_append] at nd
    have no {k v} (ek : l[k]? = some v) (hv : x ∈ f v) (ha : x ∈ f a) : False :=
      nd.2.2 x ha x (List.mem_flatMap.2 ⟨v, List.mem_of_getElem? ek, hv⟩) rfl
    cases d <;> cases d'
    · rfl
    · cases e; exact (no e' h' h).elim
    · cases e'; exact (no e h h').elim
    · exact congrArg _ (ih nd.2.1 e e')

theorem draw_unique (g : F.Good C P D) (sh : Shape F.path) {id d d' c c' m m' mono mono' fr fr'} (e : F.op (d + 3) = .certify c m mono fr)
    (e' : F.op (d' + 3) = .certify c' m' mono' fr') (h : (Item.stock id, Subfield.big) ∈ fr) (h' : (Item.stock id, Subfield.big) ∈ fr') : d = d' := by
  have key {d c m mono fr} (e : F.op (d + 3) = .certify c m mono fr) (h : (Item.stock id, Subfield.big) ∈ fr) :
      ∃ u, F.path[d]? = some u ∧ id ∈ u.stocked := by
    obtain ⟨t, y, fresh, ids, et, o, -, -, rfl, w⟩ := sh.certify _ _ _ _ _ e
    obtain rfl : d = t := by omega
    have mem : id ∈ (opAt F.path d).stocked := by
      rw [o]
      rcases List.mem_append.1 h with h | h
      · obtain ⟨_, z⟩ := w _ h; cases z
      · exact List.mem_filterMap.2 ⟨_, List.mem_append_left _ h, rfl⟩
    cases x : F.path[d]? with
    | none => simp [opAt, List.getD, x] at o
    | some u => exact ⟨u, rfl, by simpa [opAt, List.getD, x] using mem⟩
  obtain ⟨u, a, b⟩ := key e h
  obtain ⟨u', a', b'⟩ := key e' h'
  exact index_unique (g.path ▸ (g.valid.fits _ (Three.Paths.follow_branch _ _)).stocked) a a' b b'

theorem transfer (ho : OrderStep) (g : F.Good C P D) (sp : Shape F.path) {a w} (M : S.Meet F F' a w) (at_ : S.At F.path) (st : Stable F S.Y) (st' : Stable F' S.Y)
    {T T'} (E : Ended F S T) (E' : Ended F' S T') :
    lucky S.Y.p S.Y.ps S.s T' (errs F' S.Y T') = lucky S.Y.p S.Y.ps S.s T (errs F S.Y T) ∧
    T' S.s = fun k => if k < S.Y.p.tossed S.s then T S.s k + w k else 0 := by
  have O := ho n G F C P D a g
  obtain ⟨c, hs'⟩ := at_
  obtain ⟨i, re⟩ := M.first
  have hi := honest_of_reach re
  have hon {j} (h : F.Honest j) : F'.Honest j := by rw [Full.Honest, M.corrupt]; exact h
  have lb := c.b_lt' hs'
  have l1 := c.tf_lt hs'
  have l2 := cm_lt S.Y
  have l3 := tk_lt S.Y S.s
  have rel (j) (hj : F.Honest j) := (M.past S.Y.b j (by simp only [Site.r]; omega)
    (O.barrier _ i j c.cmp (O.mono _ _ _ (by simp only [Site.r]; omega) re) hj)).2
  have mem (x) (o : Operand x) : F'.memory S.Y.last S.Y.q S.Y.ps x = F.memory S.Y.last S.Y.q S.Y.ps x := by
    rw [memory_stable st o c.b_le (Nat.le_refl _), memory_stable st' o c.b_le (Nat.le_refl _), Full.memory, Full.memory, worth_eq M.corrupt]
    exact g.worth_congr fun j hj => cell_congr o (fun _ => (rel j hj).share _ nofun nofun nofun) (rel j hj).pub
  have tos (t) (h : t < S.s) : T' t = T t := by
    have := c.tk_mono h hs'
    have o : F'.op (S.Y.tf t) = F.op (S.Y.tf t) := by simp only [Full.op, M.path]
    have x : S.Y.tf t < S.r := by simp only [Site.r, Pos.rs] at *; omega
    have y : S.r ≤ S.Y.last := by simp only [Site.r]; omega
    rw [← E.tosses i hi, ← E'.tosses i (hon hi), st.toss t S.Y.last i (by omega) (by omega) (Nat.le_refl _),
      st'.toss t S.Y.last i (by omega) (by omega) (Nat.le_refl _), ← st.toss t S.r i (by omega) x y, ← st'.toss t S.r i (by omega) x y,
      (M.past _ i (Nat.le_refl _) re).2.tosses]
  have facts := Three.checkStep _ _ c.valid
  refine ⟨?_, funext fun k => ?_⟩
  · rw [lucky, dite_eq_left facts]
    refine facts.sound.choose_spec.1 _ _ _ _ _ tos (fun t => ?_) fun t slot h => ?_
    · simp only [errs, Full.errors, mem _ (.inl ⟨t, rfl⟩), mem _ (.inr (.inl ⟨t, rfl⟩)), mem _ (.inr (.inr ⟨t, rfl⟩))]
    simp only [errs]
    split
    · next x =>
      have lt := (c.tk_mono h hs').2
      have r6 := O.mono _ (S.Y.rs t + 1) _ (by simp only [Site.r]; omega) re
      have p5 := (M.past _ i (by simp only [Site.r]; omega) r6.1).2.published
      have p6 := (M.past _ i (by simp only [Site.r]; omega) r6).2.published
      have er : F.op (S.Y.rs t) = _ := c.resh t x.1
      have sh (it) (h1 : ∀ k, it ≠ .toss S.Y.q S.s k) (h2 : ∀ c, it ≠ .pad c) (h3 : ∀ c, it ≠ .stock c) :
          F'.worth (F'.sharing (S.Y.rs t) it) = F.worth (F.sharing (S.Y.rs t) it) := by
        rw [worth_eq M.corrupt]
        refine g.worth_congr fun j hj => (M.past _ j (by simp only [Site.r]; omega) (all_reach r6 hj ?_)).2.share it h1 h2 h3
        rw [er]
        have := List.length_pos_of_mem x.2
        simp only [Committee.keys, ne_eq, List.map_eq_nil_iff, List.range_eq_nil]; omega
      rw [st.published t i x.1, st'.published t i x.1, p5, List.append_cancel_left_eq, List.map_inj_left] at p6
      simp only [Full.errors]
      rw [E.resh t slot i hi x.1 x.2, E'.resh t slot i (hon hi) x.1 x.2, sh (.reshared S.Y.q t slot) nofun nofun nofun,
        p6 _ (List.mem_range.2 (List.idxOf_lt_length_of_mem x.2)), facts.sumTosses T' T t fun u y => tos u (by omega)]
      refine congrArg (HAdd.hAdd _) ?_
      refine total_congr fun z hz => ?_
      obtain ⟨e1, e2⟩ := facts.sumReads T t slot _ _ x.1 x.2 (fun u => ⟨mem _ (.inl ⟨u, rfl⟩), mem _ (.inr (.inl ⟨u, rfl⟩))⟩) (fun ef l => by
        refine Eq.trans ?_ ((sh (.part S.Y.q l) nofun nofun nofun).trans ?_)
        · exact congrArg F'.worth (funext fun j => by rw [ef]; exact st'.part j l)
        · exact congrArg F.worth (funext fun j => by rw [ef]; exact (st.part j l).symm)) z hz
      rw [e1, e2]
    · rfl
  · rw [E'.toss, E.toss]
    split
    · next l =>
      obtain ⟨d, _, _, _, _, hd, cm, ce, fm, mem, sv⟩ := st.source S.s k hs' l
      obtain ⟨d', _, _, _, _, hd', -, ce', fm', -, sv'⟩ := st'.source S.s k hs' l
      obtain rfl : d = d' := draw_unique g sp ce (by rw [← ce']; simp only [Full.op, M.path]) fm fm'
      rw [worth_eq M.corrupt]
      refine g.worth_shift fun j hj p => ?_
      have x : S.Y.tk (2 * S.s) < S.r := Nat.lt_succ_self _
      simp only [Full.sharing, (sv j).2 _ x l3, (sv' j).2 _ x l3]
      exact (M.past (d + 1) j (by simp only [Site.r]; omega)
        (O.barrier _ i j cm (O.mono _ _ _ (by simp only [Site.r]; omega) re) hj)).2.stock k l mem p
    · rfl

end Faest.Shamir.Miss

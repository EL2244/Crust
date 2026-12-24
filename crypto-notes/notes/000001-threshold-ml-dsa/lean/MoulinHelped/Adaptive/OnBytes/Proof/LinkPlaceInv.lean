-- Counterpart under static corruption: `MoulinHelped.Proof.LinkPlaceInv`.
import MoulinHelped.Adaptive.OnBytes.Proof.LinkPlaceCall
import MoulinHelped.Adaptive.OnBytes.Proof.LinkPlaceFrame
import MoulinHelped.Adaptive.OnBytes.Proof.FastLinkPlacePoint
open MoulinMajority Moulin
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Place
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Common.Hop (val)
open Common (Game)
open Common.Hop (val_ret val_draw val_ask avg_le_avg fixed_bind fixed_map fixed_pure)
open Common.Hop.Key (avg_bind' avg_comm avg_const avg_mono avg_map)
open Moulin.Proof.Box (Ora X)
open MoulinHelped.Adaptive.OnBytes.Fast.Link
open scoped ENNReal
variable {G : Setup}

def Owns (F : Finset (Party G)) (s : HiddenStore G) (L : List (First G)) (x : Place) (e : Ent G) : Prop := ∃ y ∈ L, ∃ j ∈ others y.2.2, Placed F y.2.2 j ∧
  Dir y.2.2 j e.2.1 e.2.2.1 ∧ e.1 = y.2.1 ∧ pt s y.2.2 j e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2 = some x
def Pts (s : HiddenStore G) (L : List (First G)) (x : Place) : Prop :=
  ∃ y ∈ L, ∃ j ∈ others y.2.2, ∃ a b u h, Dir y.2.2 j a b ∧ pt s y.2.2 j a b u h = some x
/-- The points of the dithers that parties outside F have drawn. -/
def Diths (F : Finset (Party G)) (S : List (ℕ × Link G)) (x : Place) : Prop := ∃ e l, S.lookup e = some l ∧ l.party ∉ F ∧ ∃ i c : ℕ, l.seeds[i]? = some c ∧
  ∃ j < 8, x = (2, c, label "dither", encode (l.dither i ++ [le 2 j]))
/-- The points of the wide masks of seed c. -/
def WideAt (c : ℕ) (x : Place) : Prop := ∃ j < 4, x = (2, c, label "draw", encode [text "wide", le 2 j])
/-- The points of the wide masks that parties outside F took past their commit point. -/
def Wides (F : Finset (Party G)) (L : List (First G)) (S : List (ℕ × ℕ × (ℕ ⊕ ℕ))) (x : Place) : Prop :=
  ∃ w ∈ S, w.2.2.isRight ∧ (∃ y ∈ L, y.1 = w.1 ∧ y.2.2.party ∉ F) ∧ WideAt w.2.1 x
/-- The points of samplers that the left store has fixed and the right store may not have. -/
def Pend (F : Finset (Party G)) (W : Watch G) (x : Place) : Prop := Diths F W.seconds x ∨ Wides F W.firsts W.wides x
/-- All points of samplers that have been read. -/
def Samp (W : Watch G) (x : Place) : Prop := Diths ∅ W.seconds x ∨ ∃ w ∈ W.wides, WideAt w.2.1 x
def Told (s : HiddenStore G) (l : Link G) (j a b : Party G) (A : PairStreams) : Prop :=
  ∀ u h p, u ≠ .online → pt s l j a b u h = some p → Has s p h (halfOf h (A u))
structure Inv (W : Watch G) (z : Stand G) (s : HiddenStore G) : Prop where
  seated : Seated z
  counted : Counted s
  seeded : ∀ c ∈ W.seeded, s.names[c]? = some (.inl c)
  pairs : Pairs z.fallen s W.firsts
  range : ∀ y ∈ W.firsts, ∀ j ∈ others y.2.2, y.2.2.keys j < s.pairs.length ∧
    (j ∈ y.2.2.task.partners y.2.2.party → y.2.2.runs j < s.names.length) ∧ ∀ c ∈ W.seeded, runOf s y.2.2 j ≠ some (.inl c)
  seeds : ∀ y ∈ W.firsts, y.2.2.seeds.Nodup ∧ y.2.2.seeds ⊆ W.seeded ∧ ∀ y' ∈ W.firsts, y'.1 ≠ y.1 → y.2.2.seeds.Disjoint y'.2.2.seeds
  shown : ∀ c ∈ s.disclosed.map (·.1), c ∈ W.out ∨ ∃ y ∈ W.firsts, (∃ j ∈ others y.2.2, runOf s y.2.2 j = some (.inl c)) ∨
    c ∈ y.2.2.seeds ∧ ((W.seconds.lookup y.1).isSome ∨ ∃ a, z.w.runs[y.1]? = some a ∧ a.wait = none)
  named : ∀ y ∈ W.firsts, ∃ a, z.w.runs[y.1]? = some a ∧ a.transcript.past ≠ [] ∧ ∀ j ∈ others y.2.2, ∃ A, a.own.1.named j = some A ∧
    Told s y.2.2 j y.2.2.party j A.1 ∧ Told s y.2.2 j j y.2.2.party A.2
  dith : ∀ e l, W.seconds.lookup e = some l → (∃ y ∈ W.firsts, y.1 = e ∧ y.2.2.party = l.party ∧ y.2.2.task = l.task ∧ y.2.2.sid = l.sid ∧
    y.2.2.seeds = l.seeds) ∧ (l.seeds ≠ [] → l.ditherSalt ≠ []) ∧ ∃ a, z.w.runs[e]? = some a ∧ 2 ≤ a.transcript.past.length ∧
    ∀ i c : ℕ, l.seeds[i]? = some c → ∀ p ∈ (Disclosure.dither (l.dither i) l.task.roundingRow (a.own.2 i)).points c, s.fixed.lookup p.1 = some p.2
  owned : ∀ x e, Owns z.fallen s W.firsts x e → (s.fixed.lookup x).isSome
  sub : ∀ c ∈ s.shownPairs.map (·.1), c ∈ s.shownKems
  quiet : ∀ y ∈ W.firsts, y.2.2.party ∉ z.fallen → ∀ c ∈ y.2.2.seeds, c ∉ W.out
  pads : PadsOk z.fallen s W.firsts (W.pads.map (·.1))
  lates : ∀ y ∈ W.firsts, ∀ j ∈ others y.2.2, Placed z.fallen y.2.2 j → ∀ a b h, Dir y.2.2 j a b →
    ∃ p v, pt s y.2.2 j a b .online h = some p ∧ Has s p h v
  seals : SealsOk z.fallen s W.firsts (W.pads.map (·.1)) W.seals
  ties : ∀ y ∈ W.pads, y.1.party ∈ y.1.task.signers ∧ y.2 = ⟨y.1.task, y.1.past⟩ ∧ ∀ y' ∈ W.pads, y.2 = y'.2 → padKey y.1 = padKey y'.1
  powned : ∀ x e, POwns z.fallen s (W.pads.map (·.1)) x e → (s.fixed.lookup x).isSome
  sealed : ∀ l ∈ W.seals, (∀ l' ∈ W.seals, l'.first = l.first → l' = l) ∧ l.fallen ⊆ z.fallen ∧ ∃ y ∈ W.firsts, y.1 = l.first ∧ y.2.2.party = l.party ∧ y.2.2.sid = l.sid ∧
    (l.task.receivers = ∅ ∧ y.2.2.task.receivers = ∅ ∧ l.task.Ok ∧ l.party ∈ l.task.parties) ∧
    ∀ j ∈ dmates l.fallen l, j ∈ others y.2.2 ∧ j ∉ y.2.2.apart ∧ pairOf s y.2.2 j = pairOf s l j
  wides : ∀ w ∈ W.wides, W.wides.lookup w.1 = some w.2 ∧ w.2.1 ∈ W.seeded ∧ (∀ y ∈ W.firsts, w.2.1 ∉ y.2.2.seeds) ∧
    (∀ w' ∈ W.wides, w'.2.1 = w.2.1 → w' = w) ∧ ∃ y ∈ W.firsts, y.1 = w.1 ∧ ∀ e, w.2.2 = .inr e → ∃ a, z.s.runs[e]? = some a ∧ a.party = y.2.2.party ∧
      ∀ p ∈ (Disclosure.wide (a.own.2 .wideMask)).points w.2.1, s.fixed.lookup p.1 = some p.2
abbrev Owners (F : Finset (Party G)) (s : HiddenStore G) (L : List (First G)) (P : Place → Ent G → Prop) (x : Place) (e : Ent G) : Prop := Owns F s L x e ∨ P x e
abbrev padsOf (W : Watch G) (F : Finset (Party G)) (s : HiddenStore G) : Place → Ent G → Prop := POwns F s (W.pads.map (·.1))
abbrev keysOf (W : Watch G) : List (SessionId G) := W.firsts.map (·.2.1) ++ W.pads.map (padKey ·.1)
abbrev CoreAt (W : Watch G) (F : Finset (Party G)) (s : HiddenStore G) : Tri G → Prop :=
  Core (Seals F s W.seals) F (keysOf W) (Owners F s W.firsts (padsOf W F s)) (fun x => ((Pts s W.firsts x ∨ Samp W x) ∨ ∃ e, POwns ∅ s (W.pads.map (·.1)) x e) ∨ ∃ q, Seals ∅ s W.seals x q) (Pend F W)
variable {W W' : Watch G} {z z' : Stand G} {s s' : HiddenStore G} {L : List (First G)} {t : Tri G} {F : Finset (Party G)}
theorem Diths.inner {S x} (h : Diths F S x) : Inner x ∧ x.1 = 2 ∧ x.2.2.1 = label "dither" := by
  obtain ⟨e, l, -, -, i, c, -, j, -, rfl⟩ := h
  exact ⟨⟨.inr rfl, label_off (by decide) (by decide) (by decide)⟩, rfl, rfl⟩
theorem WideAt.inner {c x} (h : WideAt c x) : Inner x ∧ x.1 = 2 ∧ x.2.1 = c ∧ x.2.2.1 = label "draw" := by
  obtain ⟨j, -, rfl⟩ := h
  exact ⟨⟨.inr rfl, label_off (by decide) (by decide) (by decide)⟩, rfl, rfl, rfl⟩
theorem Pend.side {x} (h : Pend F W x) : Inner x ∧ Side x.2.2.1 := by
  rcases h with h | ⟨w, -, -, -, h⟩
  exacts [⟨h.inner.1, by rw [h.inner.2.2]; simp [Side]⟩, ⟨h.inner.1, by rw [h.inner.2.2.2]; simp [Side]⟩]
theorem Samp.side {x} (h : Samp W x) : Inner x ∧ Side x.2.2.1 := by
  rcases h with h | ⟨w, -, h⟩
  exacts [⟨h.inner.1, by rw [h.inner.2.2]; simp [Side]⟩, ⟨h.inner.1, by rw [h.inner.2.2.2]; simp [Side]⟩]
theorem Pend.samp {x} (h : Pend F W x) : Samp W x :=
  h.imp (fun ⟨e, l, a, _, b⟩ => ⟨e, l, a, notMem_empty _, b⟩) fun ⟨w, m, _, _, h⟩ => ⟨w, m, h⟩
theorem labels_ok : ∀ x, (∃ e, Owns F s L x e) ∨ Pend F W x → Inner x := by
  rintro p (⟨e, y, -, j, -, -, -, -, q⟩ | h)
  exacts [(pt_facts q).2.2, h.side.1]
theorem labels_owners {P : List (Link G)} : ∀ x, (∃ e, Owners F s L (POwns F s P) x e) ∨ Pend F W x → Inner x := by
  rintro p (⟨e, ⟨y, -, j, -, -, -, -, q⟩ | u⟩ | h)
  · exact (pt_facts q).2.2
  · obtain ⟨a, b⟩ := u.one
    refine ⟨.inl a, ?_⟩
    rw [b]; exact label_off (by decide) (by decide) (by decide)
  · exact h.side.1
theorem unowned {P Q : List (Link G)} (o : SealsOk F s L P Q) (p q e) (u : Seals F s Q p q) : ¬ Owners F s L (POwns F s P) p e :=
  fun w => w.elim (fun ⟨_, hy, _, _, _, _, _, w⟩ => o.off u hy w) (o.pad u)
def Stable (s s' : HiddenStore G) (L : List (First G)) : Prop :=
  ∀ y ∈ L, ∀ j ∈ others y.2.2, pairOf s' y.2.2 j = pairOf s y.2.2 j ∧ runOf s' y.2.2 j = runOf s y.2.2 j
theorem Stable.of_eq (p : s'.pairs = s.pairs) (n : s'.names = s.names) : Stable s s' L := fun _ _ _ _ => by simp [pairOf, runOf, p, n]
theorem Stable.pt (h : Stable s s' L) {y j} (hy : y ∈ L) (m : j ∈ others y.2.2) : Place.pt s' y.2.2 j = Place.pt s y.2.2 j := by
  funext a b u q; unfold Place.pt; rw [(h y hy j m).1, (h y hy j m).2]
theorem Stable.owns (h : Stable s s' L) : Owns F s' L = Owns F s L := by
  funext x e; apply propext
  exact exists_congr fun y => and_congr_right fun hy => exists_congr fun j => and_congr_right fun m => by rw [h.pt hy m]
theorem Stable.pts (h : Stable s s' L) : Pts s' L = Pts s L := by
  funext x; apply propext
  exact exists_congr fun y => and_congr_right fun hy => exists_congr fun j => and_congr_right fun m => by rw [h.pt hy m]
theorem Stable.pairs (h : Stable s s' L) (P : Pairs F s L) : Pairs F s' L := ⟨P.1, fun y hy y' hy' => ⟨(P.2 y hy y' hy').1, fun j m j' m' q => by
  have := (P.2 y hy y' hy').2 j m j' m' q
  unfold Cond at *; rwa [(h y hy j m).1, (h y hy j m).2, (h y' hy' j' m').1, (h y' hy' j' m').2]⟩⟩
theorem get_prefix {A : Type} {l l' : List A} (h : l <+: l') {n : ℕ} (b : n < l.length) : l'[n]? = l[n]? := by
  obtain ⟨m, rfl⟩ := h; exact List.getElem?_append_left b
theorem Inv.stable (i : Inv W z s) (p : s.pairs <+: s'.pairs) (n : s.names <+: s'.names) : Stable s s' W.firsts := fun y hy j m => by
  obtain ⟨a, b, -⟩ := i.range y hy j m
  refine ⟨get_prefix p a, ?_⟩
  unfold runOf; split_ifs with q
  exacts [get_prefix n (b q), rfl]
/-- The two watches hold the same first and second replies, wide steps, shown names, steps of four rounds and deposits. -/
def Alike (W W' : Watch G) : Prop := W'.firsts = W.firsts ∧ W'.seconds = W.seconds ∧ W'.wides = W.wides ∧ W'.out = W.out ∧ W'.pads = W.pads ∧ W'.seals = W.seals
theorem Inv.pass (i : Inv W z s) (al : Alike W W') (kz : Kept' z z') (fz : z'.falls = z.falls)
    (p : s.pairs <+: s'.pairs) (n : s.names <+: s'.names) (g : ∀ x y, s.fixed.lookup x = some y → s'.fixed.lookup x = some y)
    (cn : Counted s') (sd : ∀ c ∈ W'.seeded, c ∈ W.seeded ∨ c = s.names.length ∧ s'.names[c]? = some (.inl c)) (sd' : W.seeded ⊆ W'.seeded)
    (sh : ∀ c ∈ s'.disclosed.map (·.1), c ∈ s.disclosed.map (·.1) ∨ ∃ y ∈ W.firsts, (∃ j ∈ others y.2.2, runOf s y.2.2 j = some (.inl c)) ∨
      c ∈ y.2.2.seeds ∧ ((W.seconds.lookup y.1).isSome ∨ ∃ a, z'.w.runs[y.1]? = some a ∧ a.wait = none))
    (sp : s'.shownPairs = s.shownPairs ∧ s'.shownKems = s.shownKems) : Inv W' z' s' := by
  obtain ⟨f, e, ws, ou, pd, sl⟩ := al
  have fz : z'.fallen = z.fallen := by unfold Stand.fallen; rw [fz]
  have st := i.stable p n
  have ps := i.pads.stable p
  have ss := i.seals.stable p
  have s0 := i.seals.stable0 p
  refine ⟨kz.2.1 i.seated, cn, fun c m => ?_, f ▸ fz ▸ st.pairs i.pairs, ?_, ?_, fun c m => ?_, ?_, ?_, ?_, ?_, ?_,
    by rw [fz, f, pd]; exact ps.ok i.pads sp.2 p.length_le,
    by rw [f, fz]; exact fun y hy j m pl a b h d => let ⟨q, v, u, w⟩ := i.lates y hy j m pl a b h d; ⟨q, v, by rw [st.pt hy m]; exact u, g _ _ w.1, w.2⟩,
    by rw [fz, f, pd, sl]; exact ss.ok (fun l m j mj => s0 l m (notMem_empty _) j mj) i.seals sp.2,
    by rw [pd]; exact i.ties,
    by rw [fz, pd, ps.owns]; exact fun x e o => let ⟨y, w⟩ := Option.isSome_iff_exists.1 (i.powned x e o); by rw [g _ _ w]; rfl, ?_, ?_⟩
  · rcases sd c m with m | m
    · have := i.seeded c m; rw [get_prefix n (List.getElem?_eq_some_iff.1 this).1, this]
    · exact m.2
  · rw [f]; intro y hy j m
    obtain ⟨a, b, c⟩ := i.range y hy j m
    refine ⟨a.trans_le p.length_le, fun q => (b q).trans_le n.length_le, fun c' m' => ?_⟩
    rw [(st y hy j m).2]
    refine (sd c' m').elim (c c') fun q w => ?_
    unfold runOf at w; split_ifs at w
    exact (i.counted.1 c' (List.mem_of_getElem? w)).ne q.1
  · rw [f]; exact fun y hy => ⟨(i.seeds y hy).1, List.Subset.trans (i.seeds y hy).2.1 sd', (i.seeds y hy).2.2⟩
  · rw [f, e, ou]
    rcases sh c m with m | ⟨y, hy, q⟩
    · obtain q | ⟨y, hy, q⟩ := i.shown c m
      · exact .inl q
      refine .inr ⟨y, hy, q.imp (fun ⟨j, m, q⟩ => ⟨j, m, (st y hy j m).2 ▸ q⟩) fun q => ⟨q.1, q.2.imp_right fun ⟨a, ha, w⟩ => ?_⟩⟩
      obtain ⟨a', ha', sm⟩ := kz.1 _ a ha; exact ⟨a', ha', sm.2.2.2 w⟩
    · exact .inr ⟨y, hy, q.imp_left fun ⟨j, m, q⟩ => ⟨j, m, (st y hy j m).2 ▸ q⟩⟩
  · rw [f]; intro y hy
    obtain ⟨a, ha, np, h⟩ := i.named y hy
    obtain ⟨a', ha', sm⟩ := kz.1 _ a ha
    refine ⟨a', ha', fun q => np (List.length_eq_zero_iff.1 (by have := sm.2.2.1; rw [q] at this; simpa using this)), fun j m => ?_⟩
    obtain ⟨A, hA, t1, t2⟩ := h j m
    have tr {a b A} (h : Told s y.2.2 j a b A) : Told s' y.2.2 j a b A := fun u q p ne w => by
      rw [st.pt hy m] at w; exact ⟨g _ _ (h u q p ne w).1, (h u q p ne w).2⟩
    exact ⟨A, sm.1 np j A hA, tr t1, tr t2⟩
  · rw [f, e]; intro e' l q
    obtain ⟨h1, h2, a, ha, n2, h⟩ := i.dith e' l q
    obtain ⟨a', ha', sm⟩ := kz.1 _ a ha
    exact ⟨h1, h2, a', ha', n2.trans sm.2.2.1, fun i c w p m => g _ _ (h i c w p (sm.2.1 n2 ▸ m))⟩
  · rw [f, fz, st.owns]; intro x e o
    obtain ⟨y, w⟩ := Option.isSome_iff_exists.1 (i.owned x e o); rw [g _ _ w]; rfl
  · rw [sp.1, sp.2]; exact i.sub
  · rw [f, fz, ou]; exact i.quiet
  · rw [sl, f, fz]; intro l m
    obtain ⟨u0, h0, y, hy, h1, h2, h3, h5, h4⟩ := i.sealed l m
    refine ⟨u0, h0, y, hy, h1, h2, h3, h5, fun j mj => ?_⟩
    obtain ⟨a, b, c⟩ := h4 j mj
    have mj' : j ∈ dmates ∅ l := by
      simp only [dmates, mem_erase, mem_sdiff] at mj ⊢; exact ⟨mj.1, mj.2.1, notMem_empty _⟩
    refine ⟨a, b, ?_⟩
    rw [(st y hy j a).1, s0 l m (notMem_empty _) j mj', c]
  · rw [f, ws]; intro w m
    obtain ⟨h1, h2, h3, h4, y, hy, h5, h6⟩ := i.wides w m
    refine ⟨h1, sd' h2, h3, h4, y, hy, h5, fun e q => ?_⟩
    obtain ⟨a, ha, b1, b2⟩ := h6 e q
    obtain ⟨a', ha', c1, c2⟩ := kz.2.2.1 e a ha
    exact ⟨a', ha', c1.trans b1, fun p m => g _ _ (b2 p (c2 ▸ m))⟩
theorem CoreAt.pass (c : CoreAt W F s t) (st : Stable s s' W.firsts) (sp : PStable F s s' (W.pads.map (·.1)) ∧ SStable F s s' W.seals)
    (s0 : SStable ∅ s s' W.seals) (p0 : PStable ∅ s s' (W.pads.map (·.1))) (al : Alike W W') : CoreAt W' F s' t := by
  obtain ⟨f, e, ws, -, pd, sl⟩ := al
  unfold CoreAt Samp Pend keysOf Owners padsOf; rw [f, e, ws, pd, sl, st.owns, st.pts, sp.1.owns, p0.owns, sp.2.seals, s0.seals]; exact c
def Twin' (W W' : Watch G) : Prop := W' = { W with misplaced := W'.misplaced }
abbrev Half (G : Setup) := (Stand G × HiddenStore G × Tabs G) × Watch G
def Good (σ : Mach G) (ν : PMF (Half G)) : Prop := Inv σ.2 σ.1.1 σ.1.2.1 ∧ ∃ s' μ W', Twin' σ.2 W' ∧
  ν = μ.map (fun T => ((σ.1.1, s', T), W')) ∧ CoreAt σ.2 σ.1.1.fallen σ.1.2.1 (σ.1.2.1, s', μ)
def Lost (σ : Mach G) : Prop := σ.2.misplaced ∨ σ.2.misstep
theorem Twin'.note (h : Twin' W W') (e : s' = { s with fixed := s'.fixed }) (x : Vault G) (y : x.Reply) : Twin' (W.note z s x y) (W'.note z s' x y) := by
  have st : W'.Steps z x = W.Steps z x := by rw [h]; cases x <;> rfl
  unfold Twin' Watch.note
  simp only [st]
  rw [h]
  cases x with
  | step l r p =>
    cases q : l.runBelow with
    | inl e => simp only [q, Sum.elim_inl]; split_ifs <;> rfl
    | inr e => simp only [q, Sum.elim_inr]
  | sec x f => cases x <;> rfl
  | fall => rw [e]; rfl
  | _ => rfl
theorem fine {x : Vault G} {y : x.Reply} {σ} (h : ¬ Lost (σ, W.note z s x y)) : W.Places z s x y ∧ W.Steps z x := by
  simp only [Lost, Watch.note, Bool.or_eq_true, decide_eq_true_eq] at h; tauto
def Goal (k : Kit G) (g : Fixed) (x : Vault G) : Prop := ∀ W z s s' μ lg, Inv W z s → CoreAt W z.fallen s (s, s', μ) →
  ∀ (F : x.Reply × Stand G × HiddenStore G × Log → ℝ≥0∞) (F' : x.Reply × Stand G × HiddenStore G × Tabs G → ℝ≥0∞),
  (∀ y σ, ¬ (W.Places z s x y ∧ W.Steps z x) → F (y, σ) = 0) →
  (∀ y z₁ t₁ lg₁, Inv (W.note z s x y) z₁ t₁.1 → CoreAt (W.note z s x y) z₁.fallen t₁.1 t₁ →
    F (y, z₁, t₁.1, lg₁) ≤ avg t₁.2.2 fun T => F' (y, z₁, t₁.2.1, T)) →
  rl k g (x.answer false) (z, s, lg) F ≤ avg μ fun T => rr k g x (x.answer true) (z, s', T) F'
theorem rl_zero {β : Type} {k : Kit G} {g : Fixed} (p : Low G β) (σ) {F : β × Stand G × HiddenStore G × Log → ℝ≥0∞} (h : ∀ r, F r = 0) {c} :
    rl k g p σ F ≤ c := ((avg_mono _ fun r => (h r).le).trans_eq (avg_const ..)).trans zero_le
end MoulinHelped.Adaptive.OnBytes.Linking.Place

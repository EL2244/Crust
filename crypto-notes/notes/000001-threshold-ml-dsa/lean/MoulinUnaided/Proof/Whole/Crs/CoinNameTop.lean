import Moulin.Proof.Majority.Roster.LoneChainClose
import MoulinUnaided.Proof.Whole.Crs.ChainBook
import MoulinUnaided.Proof.Whole.Crs.ChainLaw
import MoulinUnaided.Proof.Whole.Crs.CoinName
open Common MoulinUnaided.Whole.CrsLayer.Chain MoulinUnaided.Whole.KeyStore MoulinUnaided.Whole.LatticeCommit
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Land
open Classical
open Finset hiding val
open scoped ENNReal
open Common (avg Tab)
open Common.Hop (val)
open Common.Hop (avg_le_avg)
open Shared.Gauss.Tool.Hyb (avg_map avg_mono val_ret val_draw val_pure val_bind val_bind' val_map val_sample)
open MoulinUnaided.Whole.LatticeCommit (ComKeys Value Reply)
open MoulinUnaided.Whole.SeedLayer (Taking Narrow)
open MoulinUnaided.Whole.KeyStore (Source Ring Store Covered Suits)
open MoulinUnaided.Whole.KeyStore.Chain (spotOf halfOf Below look_cons avg_congr val_dead)
open MoulinUnaided.Whole.CrsLayer.Chain (Inv Head Level Tame keeper head_seen seen_some)
variable {G : Moulin.Engine.Setup} {F : Moulin.Engine.Face G} {α β γ : Type} {D : Finset (Fin 256)} {K : Taking F α} {ρ : Moulin.Engine.Rules G} {k : Supply D G}
  {u : Book G (ComKeys G)} {u' : Book G (Slot G)} {z : Text K} {c : Option Moulin.Engine.Coin}

theorem own_congr {t : Moulin.Engine.Task G} {j : Moulin.Engine.Party G} {a a' : Fin 4 → Pledge} (h : j ∈ t.old → ∀ e, e ≠ 3 → (a e).2.1 = (a' e).2.1)
    (h' : j ∈ t.new → (a 3).2.1 = (a' 3).2.1) :
    LatticeCommit.own t j ((List.ofFn a).flatMap (·.2.1.list)) = LatticeCommit.own t j ((List.ofFn a').flatMap (·.2.1.list)) := by
  have e (a : Fin 4 → Pledge) : (List.ofFn a).flatMap (·.2.1.list) =
      ((a 0).2.1.list ++ (a 1).2.1.list ++ (a 2).2.1.list) ++ (a 3).2.1.list := by simp [List.ofFn_succ]
  have l (a : Fin 4 → Pledge) : ((a 0).2.1.list ++ (a 1).2.1.list ++ (a 2).2.1.list).length = 5376 := by
    simp [Value.list_length]
  simp only [LatticeCommit.own, e, List.take_left' (l _), List.drop_left' (l _)]
  congr 1
  · split_ifs with q
    exacts [by rw [h q 0 nofun, h q 1 nofun, h q 2 nofun], rfl]
  · split_ifs with q
    exacts [by rw [h' q], rfl]
theorem passes_congr {Y Y' : ComKeys G} {n : Notes G} {j e d r} (h : (e = .four ∨ j ∈ d.1.old) → ∀ i ∈ e.pieces d.1, Y i = Y' i) :
    n.Passes Y j e d r ↔ n.Passes Y' j e d r :=
  and_congr_right fun _ => forall_congr' fun q => forall₂_congr fun i hi => by rw [h q i hi]
variable (K ρ k) in
def Under (g : γ × Book G (ComKeys G) → Text K → ℝ≥0∞) (g' : γ × Book G (Slot G) → (Ground K k × Blocks) × Coins G → ℝ≥0∞) : Prop :=
  ∀ a u u' z c, Tie k u u' z.1.1 → g (a, u) z ≤ g' (a, u') (renamed K k c z)
variable {g : γ × Book G (ComKeys G) → Text K → ℝ≥0∞} {g' : γ × Book G (Slot G) → (Ground K k × Blocks) × Coins G → ℝ≥0∞}
theorem hosts : Chain.Hosts ρ G.R k (textH K ρ k) (·.1.1) (·.2.1) := Chain.hosting G F α D K ρ _ G.R G.R k le_rfl
theorem lev (y : Moulin.Engine.Move (Keyed' F)) (t : Tame ρ z.1.1) {r} (hr : r ∈ (textH K ρ k (.move y) z).support)
    (hy : ∀ j t, y ≠ .start j t := by nofun) : Tame ρ r.2.1.1 ∧ Level z.1.1 r.2.1.1 := t.moves hy (hosts.move y z r hr)
theorem val_congr {Q τ : Type} {R : Q → Type} {h : (x : Q) → τ → PMF (R x × τ)} {p : Prog Q R β} {t} {g g' : β → τ → ℝ≥0∞}
    (e : Chain.Sure h p t fun b t => g b t = g' b t) : val h g p t = val h g' p t := avg_congr e
attribute [local irreducible] val Engine.Shared.answer
theorem tail_tie (hg : Under K k g g') (f : List ℕ → γ) (l : List ℕ) (N : Notes G) (m : List ℕ) (T : Tie k u u' z.1.1) (p : Prop)
    {i₀ i : Decidable p} (d o o') : val (textH K ρ k) (fun r => g (f r.1, r.2)) ((fun _ => (l, { u with notes := N, moments := m })) <$>
        @ite _ p i₀ (call (Tell.last d o)) (pure ())) z ≤
      val (nameH K ρ k) (fun r => g' (f r.1, r.2)) ((fun _ => (l, { u' with notes := N, moments := m })) <$>
        @ite _ p i (call (Tell.last d o')) (pure ())) (renamed K k c z) := by
  have T' : Tie k { u with notes := N, moments := m } { u' with notes := N, moments := m } z.1.1 :=
    ⟨rfl, T.leads, rfl, T.totals, T.gates, T.drawn, T.rings⟩
  rw [val_map, val_map]
  split_ifs
  · refine both (x := .last d o) (x' := .last d o') (f := id) (same_last d o o') fun r hr => ?_
    cases (PMF.mem_support_pure_iff _ _).1 hr
    exact hg _ _ _ _ _ T'
  · simpa only [val_pure] using hg _ _ _ _ _ T'
theorem opens_tie (hg : Under K k g g') (n : ℕ) (f : List ℕ → γ) (T : Tie k u u' z.1.1) (t : Tame ρ z.1.1)
    (now : ∀ j d y, (Chain.seenOf z.1.1)[n]? = some (j, d, some .two) → (Moulin.Engine.honest d.1.old).head? = some j → d.1.to.isSome →
      u.notes.kept.lookup (n, 1) = some y → u.moments.length < G.R) :
    val (textH K ρ k) (fun r => g (f r.1, r.2)) (opens n u) z ≤
      val (nameH K ρ k) (fun r => g' (f r.1, r.2)) (opens n u') (renamed K k c z) := by
  have stay := hg (f []) u u' z c T
  simp only [opens, val_bind, text_look, name_look, T.notes, T.moments]
  rcases hs : (Chain.seenOf z.1.1)[n]? with _ | ⟨j, d, _ | e⟩
  · simpa only [val_pure] using stay
  · simpa only [val_pure] using stay
  dsimp only
  split
  · simpa only [val_pure] using stay
  rcases hy : u.notes.kept.lookup (n, number e) with _ | y
  · simpa only [val_pure] using stay
  have q := T.drawn n
  rcases T.rings n with ⟨h1, h2⟩ | ⟨r, r', _, _, h1, h2, _, fit⟩ <;> simp only [h1, h2]
  · simp only [val_bind, val_pure]; exact tail_tie hg f _ _ _ T _ _ _ _
  rcases e1 : u'.drawn.lookup n with _ | x' <;> rcases e2 : u.drawn.lookup n with _ | x <;> rw [e1, e2] at q
  · simp only [val_bind, val_pure]; exact tail_tie hg f _ _ _ T _ _ _ _
  · cases q
  · cases q
  dsimp only
  split
  swap; · simp only [val_bind, val_pure]; exact tail_tie hg f _ _ _ T _ _ _ _
  rename_i hn
  rw [val_bind, val_bind, fit.source, T.moments, T.rest]
  let m : Lead G := ⟨u.moments.length, e, d.under e, u.rest (Chain.seenOf z.1.1) e (d.under e) j, r.source, r.two j, (x (number e)).2, y⟩
  refine both (x := .lead m) (x' := .lead { m with K := r'.two j, made := (x' (number e)).2 }) (f := id)
    (same_lead m _ _ fun h => ?_) fun a ha => ?_
  · obtain rfl : e = .two := h.1
    exact now j d y hs (Chain.under_two (d := d) ▸ hn.2) (Chain.under_two (d := d) ▸ h.2) hy
  · simp only [id]
    exact tail_tie (z := a.2) hg f _ _ _ (T.level (hosts.calm ha t).2) _ _ _ _
variable (hG : G.Ok) (hN : Narrow K) (hk : Chain.Keyed G.R k) (hw : strOf (bareOf k.2) (widesOf k.2) = k.2)
  {name : Moulin.Engine.Digest G → Moulin.Engine.Piece} {gate : ℕ → ℕ} {nb : ℕ}
include hN hk hw
theorem step_tie (x : Moulin.Engine.Act (upper F)) {g : Reply x × Book G (ComKeys G) → Text K → ℝ≥0∞} {g'} (hg : Under K k g g')
    (i : Chain.Inv ρ G.R k u z.1.1 z.2.1) (hf : z.2.1.2 = false) (T : Tie k u u' z.1.1) :
    val (textH K ρ k) g (layer D name gate nb pledges x u) z ≤
      val (nameH K ρ k) g' (layer D name gate nb pledges x u') (renamed K k c z) := by
  have H := hosts (K := K) (ρ := ρ) (k := k)
  have audit (n) {γ : Type} (f : Option (Moulin.Engine.FirstDraws G) → γ) {g : γ × Book G (ComKeys G) → Text K → ℝ≥0∞} {g'} (hg : Under K k g g') :
      val (textH K ρ k) g ((fun y => (f y, u)) <$> call (Tell.move (.audit n))) z ≤
        val (nameH K ρ k) g' ((fun y => (f y, u')) <$> call (Tell.move (.audit n))) (renamed K k c z) := by
    rw [val_map, val_map]
    exact both (x := .move (.audit n)) (x' := .move (.audit n)) (f := id) (same_audit hN n) fun r hr =>
      hg _ _ _ _ _ (T.level (lev (.audit n) i.tame hr).2)
  have own {n j e r r'} {d : Moulin.Engine.Digest G} (hs : (Chain.seenOf z.1.1)[n]? = some (j, d, e)) (h1 : u.rings.lookup n = some r)
      (h2 : u'.rings.lookup n = some r') : Fits k d.1 r r' ∧ Below G.R r.source ∧ ∀ x ∈ d.1.old, r.two x = r'.two x := by
    rcases T.rings n with ⟨q, -⟩ | ⟨a, a', j', t, q1, q2, hd, fit⟩
    · cases h1.symm.trans q
    cases h1.symm.trans q1; cases h2.symm.trans q2
    obtain ⟨rfl, rfl⟩ := hd.unique (head_seen hs)
    have low : Below G.R r.source := by
      have := (i.rings n r h1).1
      revert this
      rcases r.source with _ | ⟨s, m⟩
      exacts [fun _ => trivial, fun h => (h s m rfl).trans_le (List.idxOf_le_length.trans (i.moments_le.trans i.cap))]
    exact ⟨fit, low, fun x hx => by rw [fit.two]; exact (i.rings n r h1).2 _ _ hd hf low x hx⟩
  rcases x with ((y | s) | ⟨j, t⟩ | n | ⟨e, d⟩ | ⟨n, v⟩ | ⟨n, r, held, off⟩ | _) | p
  · simp only [layer, val_map]
    exact both (x := .move (.base (y, none))) (x' := .move (.base (y, none))) (f := id) (same_base hN y) fun r hr =>
      hg _ _ _ _ _ (T.level (lev (.base (y, none)) i.tame hr).2)
  · simp only [layer, val_map]
    exact both (x := .block s) (x' := .block s) (f := id) (same_block s) fun r hr => hg _ _ _ _ _ (T.level (H.calm hr i.tame).2)
  · have src : u'.source D gate t = u.source D gate t := by rw [Book.source, Book.source, T.gates]
    simp only [layer, T.notes, T.leads, T.moments, src]
    split
    · simpa only [val_pure] using hg _ _ _ _ _ T
    rcases hs : u.source D gate t with _ | s
    · simpa only [val_pure] using hg _ _ _ _ _ T
    simp only [val_bind, text_look, name_look]
    refine both (x := .start j (t.at (second s)) s) (x' := .start j (t.at (second s)) s) (f := id) (same_start hN hk hw i hf hs j)
      fun a ha => ?_
    obtain e | ⟨hy, tame, b⟩ := i.tame.start (H.start _ _ _ _ a ha)
    · simp only [id, show a.1 = none from (Prod.mk.inj e).1, val_pure]
      exact hg _ _ _ _ _ (by rw [show a.2.1.1 = _ from (Prod.mk.inj e).2]; exact T)
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hy
    have wr : a.2.2.1 = z.2.1 := H.wr_eq ha
    obtain ⟨b2, h2, set⟩ := (i.source hk hs (Chain.at_ok b.task.1)).2 hf (source_set i hf hs).1
    obtain ⟨m1, -, m3⟩ := source_make hs
    have h4 : a.2.2.1.1 (spotOf (.fixed (t.kind matches .hand ..))) = some ((k.first.1 none).getD b2) := by
      rw [wr, show spotOf _ = none from rfl, i.first, first_eq]; rfl
    have four : ∀ x ∈ t.new, ((k.first.1 none).getD b2).keys (t.kind matches .hand ..) x =
        (k.1.ring (.inl (t.kind matches .hand ..))).1 x := fun x hx => by
      obtain ⟨ρ', hρ', hx⟩ : ∃ r ∈ t.to, x ∈ G.on r := by
        unfold Moulin.Engine.Task.new at hx
        cases q : t.to <;> simp_all
      simp only [first_eq, Option.getD_some, Block.keys, Store.ring, hk.fixed, (mem_filter.1 hx).2]
      exact (if_pos (m3 _ hρ')).symm
    have h2' : a.2.2.1.1 (spotOf s) = some b2 := wr ▸ h2
    simp only [id, show a.1 = some y from hy, val_bind, val_sample, val_pure, pledges, avg_map]
    refine (text_ring h2' _).trans_le ((text_ring h4 _).trans_le (le_of_le_of_eq ?_ ((name_ring ..).trans (name_ring ..)).symm))
    refine avg_mono _ fun o => ?_
    refine le_of_le_of_eq ?_ (congrArg (fun m => g' ((some y, m), _) _) (own_congr (t := t) (j := j)
      (a := fun e => ((o e).1, com (if e = 3 then ((k.first.1 none).getD b2).keys (t.kind matches .hand ..) j else
        b2.keys (halfOf s) j) (digits (o e).1.val) (o e).2, (o e).2))
      (fun hj e he => by simp only [if_neg he, (set j hj).1]) fun hj => by simp only [if_true]; exact congrArg (com · _ _) (four j hj)))
    have len : (Chain.seenOf z.1.1).length = z.1.1.runs.length := List.length_map _
    refine hg _ _ _ _ _ ⟨?_, rfl, rfl, T.totals, T.gates, fun n => ?_, fun n => ?_⟩
    · exact congrArg (fun m => (⟨(_, m) :: _, _, _⟩ : Notes G)) (own_congr (fun hj e he => by simp only [if_neg he, (set j hj).1])
        fun hj => by simp only [if_true]; exact congrArg (com · _ _) (four j hj).symm)
    all_goals simp only [look_cons, len]
    all_goals split_ifs with q
    · simp only [Option.map_some]
    · exact T.drawn n
    · exact .inr ⟨_, _, j, _, rfl, rfl, (b.head ..).2 (.inr ⟨q, rfl, rfl⟩), rfl, rfl, rfl, rfl,
        fun x hx => four x (by rw [Moulin.Engine.Task.new, Chain.at_to] at hx; exact hx), m1⟩
    · exact (T.mono fun _ _ _ h => (b.head ..).2 (.inl h)).rings n
  · exact audit n (·, []) hg
  · simpa only [layer, val_pure] using hg _ _ _ _ _ T
  · simp only [layer, val_bind, text_look, name_look]
    rcases hs : (Chain.seenOf z.1.1)[n]? with _ | ⟨j, d, e⟩
    · simpa only [val_pure] using hg _ _ _ _ _ T
    rcases T.rings n with ⟨h1, h2⟩ | ⟨r, r', -, -, h1, h2, -⟩ <;> simp only [h1, h2]
    · simpa only [val_pure] using hg _ _ _ _ _ T
    obtain ⟨fit, low, two⟩ := own hs h1 h2
    simp only [val_bind, val_pure, T.totals, T.moments, T.gates]
    refine both (F := F) (x := .move (.pass n (v, r.name))) (x' := .move (.pass n (v, r'.name))) (f := id)
      (same_gate hN n v _ _ fun a ha _ => ?_) fun a ha => ?_
    · obtain ⟨a', ha', -, rfl, -⟩ := seen_some hs
      cases ha'.symm.trans ha
      refine ⟨?_, fun x hx => by rw [fit.name, two x hx, fit.two, fit.slot]⟩
      rw [fit.slot]
      have := fit.make
      revert this low
      rcases r.source with b | ⟨s, m⟩
      · exact fun _ h => h b rfl
      · intro low _
        rw [Source.slot, dif_pos (show m < G.R from low)]; trivial
    · have T' := T.level (lev (F := F) (.pass n (v, r.name)) i.tame ha).2
      dsimp only [id]
      split
      exacts [hg _ _ _ _ _ ⟨T'.notes, T'.leads, rfl, rfl, rfl, T'.drawn, T'.rings⟩, hg _ _ _ _ _ T']
  · have go {v : Book G (ComKeys G)} {v' z c} (i : Chain.Inv ρ G.R k u z.1.1 z.2.1) (T : Tie k v v' z.1.1) (e1 : v.notes = u.notes)
        (e2 : v.moments = u.moments)
        (h4 : ∀ a ∈ z.1.1.runs[n]?, ∀ q, a.wait = some (some .four, q) → (z.1.1.fours.lookup a.dg.near).isSome) :
        val (textH K ρ k) g (call (Tell.move (.reply n r held off)) >>= fun y : Moulin.Engine.Seen G =>
          (fun z => ((y, z.1), z.2)) <$> opens n v) z ≤ val (nameH K ρ k) g' (call (Tell.move (.reply n r held off)) >>=
          fun y : Moulin.Engine.Seen G => (fun z => ((y, z.1), z.2)) <$> opens n v') (renamed K k c z) := by
      simp only [val_bind, val_map]
      refine both (x := .move (.reply n r held off)) (x' := .move (.reply n r held off)) (f := id) (same_reply hN n r held off h4)
        fun a ha => ?_
      have m := lev (.reply n r held off) i.tame ha
      exact opens_tie hg n (a.1, ·) (T.level m.2) m.1 fun j d y hs hj ht hy =>
        e2 ▸ (i.level m.1 m.2).now hs hj ht (e1 ▸ hy)
    have calm {j d e} (hs : (Chain.seenOf z.1.1)[n]? = some (j, d, e)) (he : e ≠ some .four) :
        ∀ a ∈ z.1.1.runs[n]?, ∀ q, a.wait = some (some .four, q) → (z.1.1.fours.lookup a.dg.near).isSome := fun a ha q hw => by
      obtain ⟨a', ha', -, -, e'⟩ := seen_some hs
      cases ha'.symm.trans ha
      rw [hw] at e'
      exact absurd e'.symm he
    have drop := audit n (fun _ => ((none, []) : Moulin.Engine.Seen G × List ℕ)) hg
    simp only [layer, val_bind, text_look, name_look, T.notes]
    rcases hs : (Chain.seenOf z.1.1)[n]? with _ | ⟨j, d, e⟩
    · refine go i T rfl rfl fun a ha => ?_
      rw [Chain.seenOf, List.getElem?_map, show z.1.1.runs[n]? = some a from ha] at hs
      cases hs
    dsimp only
    split
    · exact drop
    rcases e with _ | e
    · exact go i T rfl rfl (calm hs nofun)
    rcases T.rings n with ⟨h1, h2⟩ | ⟨x, x', -, -, h1, h2, -⟩ <;> simp only [h1, h2]
    · exact drop
    obtain ⟨fit, -, two⟩ := own hs h1 h2
    have keys : u.notes.Passes (if e = .four then x'.four else x'.two) j e d r ↔ u.notes.Passes (if e = .four then x.four else x.two) j e d r :=
      passes_congr fun q y hy => by
        by_cases h4 : e = .four
        · subst h4; simp only [if_true]; exact (fit.four y hy).symm
        · simp only [if_neg h4]
          exact (two y (by cases e <;> first | exact hy | exact absurd rfl h4)).symm
    by_cases hp : u.notes.Passes (if e = .four then x.four else x.two) j e d r
    swap; · rw [if_neg hp, if_neg (mt keys.1 hp)]; exact drop
    rw [if_pos hp, if_pos (keys.2 hp)]
    by_cases uses : e = .four ∨ j ∈ d.1.old
    swap; · rw [if_neg uses, if_neg uses]; exact go i T rfl rfl (calm hs fun q => uses (.inl (Option.some.inj q)))
    rw [if_pos uses, if_pos uses, val_bind, val_bind]
    refine both (x := .ask _) (x' := .ask _) (f := id) (same_ask _) fun a ha => ?_
    have i1 := H.kept (.ask _) nofun nofun i (by nofun) a ((PMF.mem_support_bind_iff _ _ _).2 ⟨a, ha, (PMF.mem_support_pure_iff _ _).2 rfl⟩)
    obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ha
    rw [val_bind, val_bind]
    refine both (x := .fix e d b.1) (x' := .fix e d b.1) (f := id) (same_fix e d b.1) fun a ha => ?_
    cases (PMF.mem_support_pure_iff _ _).1 ha
    have m := i.tame.fix e d b.1
    refine go (i1.level m.1 m.2) ?_ (by split <;> rfl) (by split <;> rfl) fun a ha q hw => ?_
    · have T' := T.level m.2
      split
      exacts [⟨rfl, T'.leads, T'.moments, congrArg _ T'.totals, T'.gates, T'.drawn, T'.rings⟩, T']
    · obtain ⟨a', ha', -, rfl, e'⟩ := seen_some hs
      cases ha'.symm.trans ha
      rw [hw] at e'
      cases e'
      simp only [Moulin.Engine.World.fix, if_true, List.lookup_cons_self, Option.isSome_some]
  · simp only [layer, val_map, text_look, name_look]
    exact hg _ _ _ _ _ T
  · simp only [layer, val_map]
    exact both (x := .ask p) (x' := .ask p) (f := id) (same_ask p) fun r hr => hg _ _ _ _ _ (T.level (H.calm hr i.tame).2)
include hG in
theorem run_tie (B : Prog (Moulin.Engine.Act (upper F)) Reply α) (u u' z c) (i : Chain.Inv ρ G.R k u z.1.1 z.2.1) (T : Tie k u u' z.1.1) :
    val (textH K ρ k) (fun r z => Chain.ending K (keeper (fun _ => False) G.R k) r.1 z) (B.serve (layer D name gate nb pledges) u) z ≤
      val (nameH K ρ k) (fun r z => Moulin.Engine.Toss.pay (after K k) r.1 z.1.1.2) (B.serve (layer D name gate nb pledges) u') (renamed K k c z) := by
  have H := hosts (K := K) (ρ := ρ) (k := k)
  induction B generalizing u u' z c with
  | ret a =>
    refine (val_ret ..).trans_le (le_of_le_of_eq ?_ (val_ret (nameH K ρ k) _ (a, u') _).symm)
    unfold Chain.ending
    split
    exacts [zero_le, le_rfl]
  | draw q f ih => exact (val_draw ..).trans_le ((avg_mono _ fun b => ih b u u' z c i T).trans_eq (val_draw ..).symm)
  | ask x f ih =>
    rcases hz : z.2.1.2 with _ | _
    swap
    · refine (val_dead (fun t : Text K => t.2.1.2 = true) (fun y t ht r hr => ?_) (fun a t ht => if_pos ht) _ z hz).trans_le zero_le
      by_cases hy : Chain.Plain y
      · exact (congrArg Prod.snd (H.same y t hy r hr)).trans ht
      obtain ⟨m, rfl⟩ : ∃ m, y = .lead m := by
        by_contra q
        exact hy fun m e => absurd ⟨m, e⟩ q
      exact Bool.eq_true_of_not_eq_false fun e => by rw [((H.grows m t r hr).2 e).1] at ht; cases ht
    refine (val_bind' _ _ (layer D name gate nb pledges x u) _ z).trans_le
      (le_of_le_of_eq ?_ (val_bind' _ _ (layer D name gate nb pledges x u') _ _).symm)
    let Φ (r : Reply x × Book G (ComKeys G)) (z : Text K) := val (textH K ρ k)
      (fun r z => Chain.ending K (keeper (fun _ => False) G.R k) r.1 z) ((f r.1).serve (layer D name gate nb pledges) r.2) z
    refine (val_congr (g' := fun r z => if Chain.Inv ρ G.R k r.2 z.1.1 z.2.1 then Φ r z else 0) fun r hr =>
      (if_pos (i.step H hk hG _ x r hr)).symm).trans_le ?_
    refine step_tie hN hk hw x (g := fun r z => if Chain.Inv ρ G.R k r.2 z.1.1 z.2.1 then Φ r z else 0) (fun a v v' z c T => ?_) i hz T
    dsimp only
    split
    exacts [ih a v v' z c ‹_› T, zero_le]
omit hG hN hk hw
theorem names : Names := fun G F α D name K ρ k gate A hG hρ hN hs => by
  rw [supply, Moulin.Engine.lawM_bind, PMF.mem_support_bind_iff] at hs
  obtain ⟨x, hx, hs⟩ := hs
  rw [Moulin.Engine.lawM_bind, PMF.mem_support_bind_iff] at hs
  obtain ⟨s, hs, e⟩ := hs
  rw [Moulin.Engine.lawM_pure, PMF.mem_support_pure_iff] at e
  subst e
  have hk : Chain.Keyed G.R ((x, s) : Supply D G) := ⟨keys_cells (mem_store hx).1,
    ring_cells (fun _ => ⟨256, rfl⟩) hx, fun s _ => (stored G D hG).1 x hx s.slot⟩
  rw [Chain.laws]
  exact avg_mono _ fun y => run_tie hG hN hk (str_eq hs) _ .empty .empty
    ((⟨[], [], [], []⟩, (y.1.2, y.2), fun _ => none), Supply.first (x, s), fun _ => none) none (Chain.inv_empty hρ)
    ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => .inl ⟨rfl, rfl⟩⟩
end MoulinUnaided.Whole.CrsLayer.Land

import Refine.GyreHelpedBatch.Proof.Play.Hashed.NamesWalk
import Refine.GyreHelpedBatch.Proof.Play.Hashed.ModelLocal
/-! # Coins and echoes are named by their digests -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
variable {c : Scene} {D : Lot c} {ω : Table c.p lock} {k k' : Notes c} {t t' : Trace c} {T T' : Tab c} {B B' : Back c}

/-- The digests in the notes are those of read spots. -/
abbrev Seen (D : Lot c) (k : Notes c) (t : Trace c) : Prop := ∀ y ∈ k.seen, y.2 = D.u (.dig y.1) ∧ Spot.dig y.1 ∈ t.read
theorem Linked.mono {rid W} (h : Linked D k rid W) (st : Stable k k') : Linked D k' rid W :=
  fun U i p b hb => List.map_subset _ st.seen (h U i p b hb)
theorem coinPoint_mono {ρ rid V tag} (h : (∀ i, tag ≠ .coin i) → (priorCoin T ρ V).isSome) (le : T.Le T') :
    coinPoint D T' ρ rid V tag = coinPoint D T ρ rid V tag ∧ ((∀ i, tag ≠ .coin i) → (priorCoin T' ρ V).isSome) := by
  have same (n : ∀ i, tag ≠ .coin i) : priorCoin T' ρ V = priorCoin T ρ V := by
    obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 (h n); exact (le _ _ e).trans e.symm
  refine ⟨?_, fun n => same n ▸ h n⟩
  cases tag with
  | coin i => rfl
  | _ => simp only [coinPoint, same nofun]
theorem CoinIs.mono {ρ V tag x} (h : CoinIs D k T ρ V tag x) (st : Stable k k') (le : T.Le T') : CoinIs D k' T' ρ V tag x :=
  let ⟨rid, W, f, h1, h2, h3, h4, h5, h6, h7⟩ := h
  ⟨rid, W, f, h1.mono st, h2, h3.mono st, h4, h5, h6.trans (coinPoint_mono h7 le).1.symm, (coinPoint_mono (D := D) (rid := rid) h7 le).2⟩
theorem EchoIs.mono {ρ rid V σ d} (h : EchoIs D k T ρ rid V σ d) (st : Stable k k') (le : T.Le T') : EchoIs D k' T' ρ rid V σ d :=
  let ⟨h1, h2, h3, h4, h5⟩ := h
  ⟨h1.mono st, h2, h3.mono st, fun U r p => let ⟨tag, f, a, b⟩ := h4 U r p; ⟨tag, f, a, le _ _ b⟩, h5⟩
theorem Never.mono {x} (h : Never D k t T x) (st : Stable k k') (l : Later D.u t t') (le : T.Le T') : Never D k' t' T' x :=
  fun _ _ _ a b nb e => h _ _ _ (st.trans a) (l.trans b) nb (le.trans e)
theorem coinPoint_parts {ρ rid V} (tag) : (coinPoint D T ρ rid V tag).2.headD [] = dgOf D rid V ∧
    (coinPoint D T ρ rid V tag).1 = if ∃ i, tag = .coin i then label "coin" else label "degree" := by
  cases tag <;> exact ⟨rfl, by simp [coinPoint, coinInput]⟩
theorem CoinIs.cut {ρ V tag x} (h : CoinIs D k T ρ V tag x) : cut x = 16 := by
  obtain ⟨_, _, _, -, -, -, -, -, rfl, -⟩ := h
  refine if_pos ?_
  rw [(coinPoint_parts tag).2]; split_ifs; exacts [.inl rfl, .inr rfl]

/-! ## Chains of digests -/
theorem seen_inj (a : Apart D.u t) (sn : Seen D k t) : ∀ x ∈ k.seen.map (·.1), ∀ y ∈ k.seen.map (·.1), D.O.digest x.1 x.2 = D.O.digest y.1 y.2 → x = y := by
  intro x hx y hy e
  obtain ⟨x', hx', rfl⟩ := List.mem_map.1 hx
  obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hy
  exact a.dig_inj (sn _ hx').2 (sn _ hy').2 (congrArg ofFn e)
theorem dgOf_snoc (rid) (W : List (Input c.k)) (i) : dgOf D rid (W ++ [i]) = (broadcast i).elim (dgOf D rid W) (nextDg D.O (dgOf D rid W)) := by
  unfold dgOf
  rw [List.filterMap_append, List.foldl_append]
  rcases e : broadcast i with _ | b
  · rw [List.filterMap_cons_none e]; rfl
  · rw [List.filterMap_cons_some e]; rfl
theorem Linked.links {x W} (m : (label "batch", x) ∈ k.seen.map (·.1)) (h : Linked D k (ofFn (D.O.digest (label "batch") x)) W) :
    Links' D.O (k.seen.map (·.1)) x (W.filterMap broadcast) (dgOf D (ofFn (D.O.digest (label "batch") x)) W) := by
  induction W using List.reverseRecOn with
  | nil => exact .start m
  | append_singleton W i ih =>
    have := ih fun U j p => h U j (p.trans (List.prefix_append _ _))
    rw [dgOf_snoc, List.filterMap_append]
    rcases e : broadcast i with _ | b
    · rw [List.filterMap_cons_none e]; simpa using this
    · rw [List.filterMap_cons_some e]; exact .next this (h W i List.prefix_rfl b e)
theorem links_fold {O l x bs d} (h : Links' O l x bs d) : d = bs.foldl (nextDg O) (ofFn (O.digest (label "batch") x)) ∧
    ∀ u b, u ++ [b] <+: bs → (label "common", [u.foldl (nextDg O) (ofFn (O.digest (label "batch") x)), b]) ∈ l := by
  induction h with
  | start => exact ⟨rfl, fun u b p => by simp at p⟩
  | next _ m ih =>
    refine ⟨by rw [List.foldl_append, ← ih.1]; rfl, fun u b p => ?_⟩
    rcases List.prefix_concat_iff.1 p with e | p
    · obtain ⟨rfl, e₂⟩ := List.append_inj' e rfl
      rw [(List.cons.inj e₂).1]; exact ih.1 ▸ m
    · exact ih.2 u b p
theorem links_linked {x W d} (h : Links' D.O (k.seen.map (·.1)) x (W.filterMap broadcast) d) :
    Linked D k (ofFn (D.O.digest (label "batch") x)) W ∧ d = dgOf D (ofFn (D.O.digest (label "batch") x)) W :=
  ⟨fun U i ⟨R, e⟩ b hb => (links_fold h).2 _ b ⟨R.filterMap broadcast, by
    rw [← e, List.filterMap_append, List.filterMap_append, List.filterMap_cons_some hb]; rfl⟩, (links_fold h).1⟩
/-- Two walks with one digest belong to one batch and have the same broadcasts. -/
theorem chain_one (N : Numbered D k t) (sn : Seen D k t) {ρ ρ' rid rid' W W'} (r : RidIs D k ρ rid) (r' : RidIs D k ρ' rid')
    (l : Linked D k rid W) (l' : Linked D k rid' W') (e : dgOf D rid W = dgOf D rid' W') :
    ρ = ρ' ∧ W.filterMap broadcast = W'.filterMap broadcast := by
  obtain ⟨τ, b, -, -, -, -, h5, h6⟩ := id r
  obtain ⟨τ', b', -, -, -, -, g5, g6⟩ := id r'
  subst h5 g5
  obtain ⟨x, bs⟩ := (l.links h6).unique (seen_inj N.apart sn) (l'.links g6) e
  exact ⟨rid_back N sn r (x ▸ r'), bs⟩
theorem coin_class {n : ℕ} {W tag f} (e : (skel c n).run W = .coin tag f) : (∃ i, tag = .coin i) ↔ tag ≠ .degree := by
  rcases query_shape (query_skel c n) e with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
/-- One point is the point of one coin. -/
theorem CoinIs.unique (N : Numbered D k t) (sn : Seen D k t) {ρ V tag ρ' V' tag' x} (h : CoinIs D k T ρ V tag x) (h' : CoinIs D k T ρ' V' tag' x) :
    ρ = ρ' ∧ V = V' ∧ tag = tag' := by
  obtain ⟨rid, W, f, h1, h2, h3, h4, rfl, h6, -⟩ := h
  obtain ⟨rid', W', f', g1, g2, g3, g4, rfl, g6, -⟩ := h'
  have e := h6.symm.trans g6
  have d := congrArg (·.2.headD []) e
  have lb := congrArg Prod.fst e
  simp only [(coinPoint_parts _).1, dgOf_hashed] at d
  simp only [(coinPoint_parts _).2, coin_class h4, coin_class g4] at lb
  obtain ⟨rfl, bs⟩ := chain_one N sn h1 g1 h3 g3 d
  have ne : label "coin" ≠ label "degree" := by decide
  obtain ⟨v, rfl⟩ := h2.coin_same g2 h4 g4 bs (by split_ifs at lb <;> simp_all [ne.symm])
  exact ⟨rfl, by rw [← hashed_dull W, v, hashed_dull], rfl⟩
/-- One name, stage and digest stand for one view. -/
theorem EchoIs.unique (N : Numbered D k t) (sn : Seen D k t) {ρ ρ' rid V V' σ σ' d} (h : EchoIs D k T ρ rid V σ d) (h' : EchoIs D k T ρ' rid V' σ' d)
    (e : le 4 σ = le 4 σ') : ρ = ρ' ∧ V = V' := by
  obtain ⟨h1, h2, h3, h4, f, h5, rfl, h6⟩ := h
  obtain ⟨g1, g2, g3, g4, f', g5, rfl, g6⟩ := h'
  obtain ⟨rfl, bs⟩ := chain_one N sn h1 g1 h3 g3 (h6.symm.trans g6)
  have ns : (skel c ρ.task).run V ≠ .stop := h5 ▸ nofun
  have ns' : (skel c ρ.task).run V' ≠ .stop := g5 ▸ nofun
  have d := (h2.dull ns).1.trans h5
  have d' := (g2.dull ns').1.trans g5
  rw [← stg_dull V, ← stg_dull V'] at e
  have v := (h2.along g2 ns ns' bs).elim (fun w => echo_same (always_skel c _) w d d' e) fun w => (echo_same (always_skel c _) w d' d e.symm).symm
  refine ⟨rfl, ?_⟩
  clear d d' e ns ns' bs h5 g5 h6 g6 h2 h3 g2 g3
  induction V using List.reverseRecOn generalizing V' with
  | nil => exact (List.map_eq_nil_iff.1 v.symm).symm
  | append_singleton U i ih =>
    rcases List.eq_nil_or_concat V' with rfl | ⟨U', i', rfl⟩
    · simp at v
    rw [List.concat_eq_append] at *
    rw [List.map_append, List.map_append] at v
    obtain ⟨v1, v2⟩ := List.append_inj' v rfl
    obtain rfl := ih (fun W r p => h4 W r (p.trans (List.prefix_append _ _))) (fun W r p => g4 W r (p.trans (List.prefix_append _ _))) v1
    have v2 := (List.cons.inj v2).1
    cases i <;> cases i' <;> first | (cases v2; done) | (cases v2; rfl) | skip
    obtain ⟨_, _, a1, a2⟩ := h4 U _ List.prefix_rfl
    obtain ⟨_, _, b1, b2⟩ := g4 U _ List.prefix_rfl
    obtain ⟨rfl, -⟩ := Plan.coin.inj (a1.symm.trans b1)
    rw [Option.some.inj (a2.symm.trans b2)]
/-- The lists in the view of a helper that runs or has passed. -/
theorem Mirror.through (m : Mirror D ω k t B) {n e} (he : k.procs n = some e) (hs : e.y.stage = .running ∨ e.y.stage = .passed) :
    Through e.y.view := by
  have G := m.good _ (.refl _)
  obtain ⟨x, o, h1, -, ⟨h2, h3, h4, -⟩, -, -, h6, -⟩ := G.procs.ok n e he
  have L := (h6 hs).1
  obtain ⟨j, e1, -, -, own, -⟩ := (Reached.basic G.reach).batches n x h1
  obtain rfl : e.j = j := Sum.inl.inj (h2.symm.trans e1)
  have mem : B.s.member e.rid e.j = some x := by
    unfold State.member
    rw [show (e.rid.nonces e.j).val = n from own _ L.nonces, h1]
    exact Option.filter_eq_some_iff.2 ⟨rfl, decide_eq_true ⟨h2, L.nonces, h3, h4⟩⟩
  intro U ps p
  obtain ⟨v, f, Ls, -, -, rfl⟩ := (Reached.basic G.reach).listed _ _ _ U ps mem (L.view ▸ p)
  exact ⟨Ls, by simp [polysOf]⟩
/-- The view of a helper that runs or has passed is a walk, if its plan has not stopped. -/
theorem Mirror.walks (m : Mirror D ω k t B) {n e} (he : k.procs n = some e) (hs : e.y.stage = .running ∨ e.y.stage = .passed)
    (ns : (skel c e.t).run e.y.view ≠ .stop) : Walks c e.t e.y.view := walks_of ns (m.through he hs)
/-- A running helper at an echo. -/
theorem Mirror.echoIs (m : Mirror D ω k t B) {n e f} (he : k.procs n = some e) (hs : e.y.stage = .running) (node : e.blank blank D.zero = .echo f) :
    EchoIs D k B.T e.rid e.y.rid e.y.view (e.y.echoStage (.echo f)) e.y.dg := by
  obtain ⟨x, o, -, -, -, -, -, h6, -⟩ := (m.good _ (.refl _)).procs.ok n e he
  have J := (h6 (.inl hs)).2
  have sk := (blank_skel (O := blank) (key := D.zero) e).symm
  rw [node] at sk
  exact ⟨J.rid, m.walks he (.inl hs) (sk ▸ nofun), J.links, J.coins, _, sk, stg_map e.y nil forget f, J.dg⟩

/-! ## Reading a chain back -/
section Unwind
variable {seen : List (Inp × Dig)} (val : ∀ y ∈ seen, y.2 = D.u (.dig y.1))
include val
theorem unwind_links {f d x bs} (e : unwind seen f d = some (x, bs)) : Links' D.O (seen.map (·.1)) x bs d := by
  induction f generalizing d x bs with
  | zero => cases e
  | succ f ih =>
    obtain ⟨⟨⟨l, p⟩, v⟩, h1, e⟩ := Option.bind_eq_some_iff.1 e
    have m := List.mem_of_find?_eq_some h1
    have hv : v = D.u (.dig (l, p)) := val _ m
    have hd : ofFn v = d := by simpa only [decide_eq_true_eq] using List.find?_some h1
    dsimp only at e
    by_cases h2 : l = label "batch"
    · rw [if_pos h2] at e; cases e; subst h2
      rw [← hd, hv]; exact .start (List.mem_map.2 ⟨_, m, rfl⟩)
    rw [if_neg h2] at e
    split at e
    · split_ifs at e with h3
      obtain ⟨⟨p', bs'⟩, e', e⟩ := Option.map_eq_some_iff.1 e
      cases e; subst h3
      rw [← hd, hv]; exact .next (ih e') (List.mem_map.2 ⟨_, m, rfl⟩)
    · cases e
variable (inj : ∀ x ∈ seen.map (·.1), ∀ y ∈ seen.map (·.1), D.O.digest x.1 x.2 = D.O.digest y.1 y.2 → x = y)
include inj
theorem find_seen {z} (m : z ∈ seen.map (·.1)) : ∃ v, seen.find? (fun x => ofFn x.2 = ofFn (D.O.digest z.1 z.2)) = some (z, v) := by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 m
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (List.find?_isSome (p := fun x => ofFn x.2 = ofFn (D.O.digest y.1.1 y.1.2)).2
    ⟨y, hy, decide_eq_true (congrArg ofFn (val y hy))⟩)
  have m' := List.mem_of_find?_eq_some hw
  have e : ofFn w.2 = ofFn (D.O.digest y.1.1 y.1.2) := by simpa only [decide_eq_true_eq] using List.find?_some hw
  obtain ⟨w1, w2⟩ := w
  obtain rfl : w1 = y.1 := inj _ (List.mem_map.2 ⟨_, m', rfl⟩) _ m ((val _ m').symm.trans (List.ofFn_injective e))
  exact ⟨w2, hw⟩
theorem links_unwind {x bs d} (h : Links' D.O (seen.map (·.1)) x bs d) {f} (hf : bs.length < f) : unwind seen f d = some (x, bs) := by
  induction h generalizing f with
  | start m =>
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    obtain ⟨v, e⟩ := find_seen val inj m
    refine (congrArg (Option.bind · _) e).trans ?_
    simp only [Option.bind_some, if_true]
  | next _ m ih =>
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    obtain ⟨v, e⟩ := find_seen val inj m
    refine (congrArg (Option.bind · _) e).trans ?_
    simp only [Option.bind_some, if_true, if_neg (show label "common" ≠ label "batch" by decide), ih (f := f) (by simpa using hf), Option.map_some]
omit val in
theorem links_short {x bs d} (h : Links' D.O (seen.map (·.1)) x bs d) : bs.length < seen.length := by
  have : ∃ S : List Inp, S.Nodup ∧ S ⊆ seen.map (·.1) ∧ S.length = bs.length + 1 ∧
      ∀ z ∈ S, ∃ u, u.length ≤ bs.length ∧ Links' D.O (seen.map (·.1)) x u (ofFn (D.O.digest z.1 z.2)) := by
    induction h with
    | start m => exact ⟨[_], List.nodup_singleton _, List.cons_subset.2 ⟨m, List.nil_subset _⟩, rfl,
        fun z hz => List.mem_singleton.1 hz ▸ ⟨[], le_rfl, .start m⟩⟩
    | next h m ih =>
      obtain ⟨S, a, b, d, e⟩ := ih
      refine ⟨_ :: S, List.nodup_cons.2 ⟨fun hz => ?_, a⟩, List.cons_subset.2 ⟨m, b⟩, by simp [d], fun z hz => ?_⟩
      · obtain ⟨u, l, w⟩ := e _ hz
        rw [(w.unique inj (.next h m) rfl).2] at l
        simp at l
      · rcases List.mem_cons.1 hz with rfl | hz
        · exact ⟨_, le_rfl, .next h m⟩
        · obtain ⟨u, l, w⟩ := e z hz; exact ⟨u, by simp; omega, w⟩
  obtain ⟨S, a, b, d, -⟩ := this
  have := (List.subperm_of_subset a b).length_le
  rw [List.length_map] at this; omega
end Unwind
/-- A chain of later notes whose end was named at `t₁` was noted before. -/
theorem links_back {t₁ t₂ : Trace c} {x bs d} (h : Links' D.O (k'.seen.map (·.1)) x bs d) (sn : Seen D k' t₂) (l : Later D.u t₁ t₂) (nb : ¬ t₂.bad)
    (a : Apart D.u t₁) (old : ∀ z, Spot.dig z ∈ t₁.read → (z, D.u (.dig z)) ∈ k.seen) (m : d ∈ t₁.named) : Links' D.O (k.seen.map (·.1)) x bs d := by
  have was {z} (hz : z ∈ k'.seen.map (·.1)) (m : ofFn (D.O.digest z.1 z.2) ∈ t₁.named) : Spot.dig z ∈ t₁.read := by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
    exact l.already nb (sn y hy).2 rfl m
  induction h with
  | start hz => exact .start (List.mem_map.2 ⟨_, old _ (was hz m), rfl⟩)
  | next _ hz ih =>
    have r := was hz m
    exact .next (ih (a.parts _ r _ List.mem_cons_self)) (List.mem_map.2 ⟨_, old _ r, rfl⟩)
/-- One call of the coin hash. -/
theorem coin_call {w : Where c} {y tag v} (g : Go D.u false (serveT (serve ω w) (play (.coin (.inl y, tag))) B) t (v, B') t') :
    B'.s = B.s ∧ B'.C = B.C ∧ B'.T (.coin (.inl y, tag)) = some v ∧ B.T.Le B'.T ∧ ((B'.T = B.T ∧ t' = t) ∨ (B.T (.coin (.inl y, tag)) = none ∧
      B'.T = update B.T (.coin (.inl y, tag)) (some v) ∧ ∃ z t₁, Go D.u false (w.coinIn y.2 tag) t z t₁ ∧ (cut z = 16 → t' = t₁.taken (.front z)))) := by
  obtain ⟨e, g⟩ := (go_back rfl rfl).1 (serves_play.1 g)
  obtain ⟨a, g, e'⟩ := serves_map.1 g
  cases (Prod.mk.inj e').1
  have g := serves_call.1 g
  obtain ⟨le, u, h1, h2⟩ := cached_le g
  refine ⟨(Prod.mk.inj e').2.symm, e, h1.trans (congrArg some h2.symm), le, ?_⟩
  rcases go_cached.1 g with ⟨_, -, -, a, b⟩ | ⟨a, u', g, b, d⟩
  · exact .inl ⟨a, b⟩
  · obtain ⟨z, t₁, g1, g2⟩ := go_bind.1 g
    refine .inr ⟨a, d.trans (by rw [show v = u' from b]), z, t₁, g1, fun hc => ?_⟩
    unfold frontAt at g2
    rw [dif_pos hc] at g2
    obtain ⟨_, g2, -⟩ := go_map.1 g2
    exact (go_fresh.1 g2).2
/-- What `coinAt` finds when later notes make the input the point of a coin. -/
theorem coin_found (m : Mirror D ω k t B) {x} {t₁ t₂ : Trace c} (a : Apart D.u t₁) (dg : ∀ z, Spot.dig z ∈ t₁.read → Spot.dig z ∈ t.read)
    (bk : Spot.back x ∈ t₁.read) (l : Later D.u t₁ t₂) (nb : ¬ t₂.bad) (sn : Seen D k' t₂) {ρ V tag} (h : CoinIs D k' T ρ V tag x) :
    ∃ (τ : TaskName) (b : Bytes) (W : List (Input c.k)), let d := x.2.headD []; let bs := W.filterMap broadcast
      unwind k.seen (k.seen.length + 1) d = some ([ofFn (dig ρ.run), ofFn τ, b], bs) ∧ b.length = 64 * c.M ∧ ρ.task = c.size τ ∧
      RidIs D k' ρ (ofFn (D.O.digest (label "batch") [ofFn (dig ρ.run), ofFn τ, b])) ∧ V = Input.hashed W ∧
      ((∃ i, tag = .coin i ∧ trail (g := c.g) (bare c ρ.task) false (8 * bs.length + 8) [] bs = some (W.map dull, tag) ∧
          x = coinInput (g := c.g) ⟨.running, [], d, W.map dull, [], [], 0⟩ tag) ∨
        (tag = .degree ∧ (trail (g := c.g) (bare c ρ.task) false (8 * bs.length + 8) [] bs).isSome ∧
          trail (g := c.g) (bare c ρ.task) true (8 * bs.length + 8) [] bs = some (W.map dull, tag) ∧
          x = (label "degree", [d, three (ofFn ((priorCoin T ρ V).getD 0))]))) := by
  obtain ⟨rid, W, f, h1, h2, h3, h4, rfl, h6, -⟩ := h
  obtain ⟨τ, b, g1, g2, -, -, rfl, g6⟩ := id h1
  have d : x.2.headD [] = dgOf D (ofFn (D.O.digest (label "batch") [ofFn (dig ρ.run), ofFn τ, b])) W := by rw [h6, (coinPoint_parts _).1, dgOf_hashed]
  have lk := links_back (k := k) (h3.links g6) sn l nb a (fun z hz => m.noted z (dg z hz)) (d ▸ a.parts _ bk _ List.mem_cons_self)
  have inj := seen_inj m.numbered.apart m.seen
  refine ⟨τ, b, W, d ▸ links_unwind (fun y hy => (m.seen y hy).1) inj lk (Nat.lt_succ_of_lt (links_short inj lk)), g1, g2, h1, rfl, ?_⟩
  have tr := trail_finds h2 h4
  rcases query_shape (query_skel c ρ.task) h4 with ⟨rfl, U, ps, rfl⟩ | ⟨rfl, U, ps, r, f', rfl, e⟩
  · refine .inl ⟨_, rfl, tr, ?_⟩
    rw [d]
    rw [h6]
    simp only [coinPoint, coinInput, dgOf_hashed]
    simp only [hashed_append, List.map_append]
    rw [show Input.hashed [Input.listed ps] = [.listed ps] from rfl, List.getLast?_concat, show List.map dull [Input.listed ps] = [.listed ps] from rfl,
      List.getLast?_concat]
  · refine .inr ⟨rfl, ?_, tr, by rw [d]; rw [h6]; simp only [coinPoint, dgOf_hashed]⟩
    have w : Walks c ρ.task (U ++ [.listed ps]) := walks_of (e ▸ nofun) fun A qs p => h2.through A qs (p.trans ⟨[.coin r, .echoed], by simp⟩)
    have := trail_finds w e
    have eb : (U ++ [Input.listed ps, .coin r, .echoed]).filterMap broadcast = (U ++ [Input.listed ps]).filterMap (broadcast (c := c)) := by
      simp only [List.filterMap_append]; rfl
    rw [eb]
    exact Option.isSome_iff_exists.2 ⟨_, this⟩
end Refine.GyreHelpedBatch.Play.Hashed

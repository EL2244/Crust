import Refine.Seed.Proof.BatchTop.RareBackA
import Refine.Seed.Proof.BatchTop.RareInv

/-! # An honest post reads back in the game -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.BatchTop.Proof.Cells

open Aeneas Aeneas.Std varve Classical Common Refine.Seed Refine.Seed.Batch Refine.Seed.BatchTop
open _root_.Seed.Phase (Plan Member Body Ctx Step Inbox Got Post Part Dealing Host Scene Ranks active nameOf runOf frameOf
  countedOf context view catchUp recorded seedsIn keyPair trueDeal trueSlices)
open _root_.Seed.Phase.Real (In)
open _root_.Refine.Seed.Session (parties present packF unpackF)
open _root_.Refine.Seed.SessionTop (Posts Vk Msg Head ofBlock toBlock tabled)
open _root_.Refine.Seed.SessionTop.Proof.Cells (Dec Hit withVals)

variable {st : setup.Setup} {G : Given st}

open _root_.Refine.Seed.Batch.Proof (Many Formed)
open _root_.Refine.Seed.SessionTop (ctBytes Block)
open _root_.Refine.Seed.SessionTop.Proof.Cells.Back (packF_lt bytesOf_lt ofBlock_lt ofBlock_length toBlock_ofBlock opt_lt
  ctBytes_some)
open _root_.Refine.Seed.Session (following rising)
open _root_.Seed.Phase (Move round_cases noted split_noted slices parts dealing nodes sharing capsule joinsIn)
attribute [local irreducible] rising
variable {T : Posts} {Nm : Names st} {vk : Holder → Vk} {y : Y G} {g : Ghost G}

theorem active_host (m : Member F (τ G)) : active (host y).plan m = committee st \ m.out := by
  unfold active; congr; exact Subsingleton.elim ..
theorem outcome_moves {j : F} {b : List ℕ} {m' o} (e : outcome T Nm vk j b y g = .moves m' o) :
    ¬ Closed vk j g.σ ∧ _root_.Seed.Phase.round (host y).plan ((host y).tablesOf (g.σ.mem j) (inboxOf T Nm vk j b y g))
      ((host y).env j) (g.σ.mem j) (inboxOf T Nm vk j b y g) = some (m', o) := by
  unfold outcome at e
  split_ifs at e with c1 c2
  refine ⟨c1, ?_⟩
  split at e
  · cases e
  rename_i u v k
  cases e
  unfold Host.out at k
  dsimp only at k
  rw [show (host y).filtered (unfiltered g.σ) (inboxOf T Nm vk j b y g) = inboxOf T Nm vk j b y g from
    Twins.filtered_inbox _] at k
  exact (Option.ite_none_right_eq_some.1 k).2
theorem slices_out {A : Finset F} (hA : A ⊆ committee st) (u) : ∀ l ∉ parties st, slices (τ := τ G) A u l = none :=
  fun _ k => if_neg fun z => k (List.mem_toFinset.1 (hA z))
theorem active_in (m : Member F (τ G)) : active (host y).plan m ⊆ committee st := by
  rw [active_host]; exact Finset.sdiff_subset

/-- The slices of a post go to parties alone. -/
theorem post_slices (_hs : SetupOk st) {j : F} {b : List ℕ} {m' o} (e : outcome T Nm vk j b y g = .moves m' (some o)) :
    ∀ l ∉ parties st, o.2.2.2 l = none := by
  rcases round_cases (outcome_moves e).2 with ⟨-, -, k, -⟩ | ⟨k, -⟩ | ⟨n, s, u, ps, sl, mv, -, k⟩
  · cases k
  · cases k
  obtain rfl := Option.some.inj k
  cases mv
  case spread => exact slices_out (active_in _) _
  case spreadKeys =>
    intro l hl
    show _root_.Seed.Phase.keyList _ _ _ _ _ _ l = none
    unfold _root_.Seed.Phase.keyList
    cases ((host y).env j).tails
    · rfl
    · exact slices_out (active_in _) _ l hl
  all_goals exact fun _ _ => rfl

theorem valid_key (ok : Ok G) (s) : G.base.S.kemValid (ofBlock ((kem G).keygen s).1) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h1, -⟩ := (ok.2.2.2.2.2.2.1 _ (like_testing (T := fun _ => 0))).1.1
  obtain ⟨k, -, e⟩ := WP.spec_imp_exists (h1 (SessionTop.Proof.Outside.wideArr s))
  rw [SessionTop.Proof.Outside.wide_wideArr] at e
  have hb : ∀ v ∈ G.base.S.kemKey s, v < 256 := (show Rust.nats k.val = G.base.S.kemKey s from e) ▸ Log.Proof.nats_lt _
  show G.base.S.kemValid (ofBlock (toBlock 1568 (G.base.S.kemKey s)))
  rw [SessionTop.Proof.Machine.ofBlock_toBlock hb (ok.2.2.2.2.1.1 s).1]
  exact (ok.2.2.2.2.1.1 s).2

section Deal
variable {H : _root_.Seed.Phase.Tables F (τ G)} {fr : _root_.Seed.Phase.Frame F (τ G)} {i : F} {s : Key}
theorem mem_nodes (κ : Bool) (l : F) : l ∈ nodes (host y).plan fr κ i ↔ l = 0 ∨ l ∈ shownAt st fr.active i κ := by
  unfold nodes
  simp only [Finset.mem_insert]
  refine Iff.trans (or_congr_right List.mem_toFinset) ?_
  cases κ <;> simp [shownAt, _root_.Seed.Phase.degree]
theorem dealing_off : ∀ κ x, x ∉ shownAt st fr.active i κ → (dealing (host y).plan H fr i s).2 κ x = 0 := fun κ x hx => by
  unfold dealing
  dsimp only
  split
  · rename_i k
    obtain rfl : x = 0 := ((mem_nodes ..).1 k).resolve_right hx
    obtain rfl : κ = true := by cases κ; exact absurd (by simp [shownAt]) hx; rfl
    have e : sharing (host y).plan H fr i s true 0 = 0 := by
      rw [sharing, Session.Proof.through_at_node _ k]; simp
    rw [e]; simp
  · rfl
theorem parts_shape (hv : ∀ l, ∀ ek ∈ fr.joins l, G.base.S.kemValid (ofBlock ek)) {l p}
    (e : parts (host y).plan H fr i s l = some p) : l ∈ fr.active ∧ (∃ x, p.1 = some x) ∧ (p.2 false = none → p.2 true = none) := by
  unfold parts at e
  split_ifs at e with k
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨ek, hk, rfl⟩ := Option.map_eq_some_iff.1 hc
  refine ⟨(SessionTop.Proof.Machine.in_erase.1 k).2, ⟨_, congrArg Prod.fst (if_pos (hv l ek hk))⟩, fun a => if_pos ?_⟩
  have : l ∈ nodes (host y).plan fr false i := by
    by_contra n
    dsimp only at a
    rw [if_neg n] at a
    cases a
  rw [mem_nodes] at this ⊢
  refine this.elim .inl fun a => (List.mem_cons.1 a).imp_right fun a => ?_
  obtain ⟨n, hn, e⟩ := List.mem_map.1 a
  exact List.mem_map.2 ⟨n, List.mem_range.2 (by have := List.mem_range.1 hn; omega), e⟩
end Deal

theorem packed_lt {l : List F} {n : ℕ} (e : l.length ≤ n) (hn : n ≤ 2 ^ 36) : (packF l).length < 2 ^ 38 := by
  rw [Session.Proof.packF_length, packedLen]; omega
theorem slice_lt (hs : SetupOk st) (w : ℕ) (z : Option (Columns st → F)) :
    (∀ v ∈ sliceBytes w z, v < 256) ∧ (sliceBytes w z).length < 2 ^ 38 := by
  have hk : keys st ≤ 2 ^ 14 := hs.2.2.2.2.2.2.2.1
  have hw : width st ≤ 2 ^ 36 := by
    have := hs.2.1; have := hs.2.2.1
    exact (Nat.div_le_self ..).trans (by omega)
  refine ⟨opt_lt _ z, ?_⟩
  rcases z with _ | z
  · exact Nat.pos_of_ne_zero (by norm_num)
  · exact packed_lt (n := width st) (by simp) hw
theorem digest_lt (d : Dig) : (Log.bytesOf d).length < 2 ^ 40 := by rw [Log.Proof.bytesOf_length]; norm_num

/-- A post of a round in which nothing meets reads back. -/
theorem back (ok : Ok G) {j : F} {b : List ℕ} (hb : ∀ v ∈ b, v < 256) (hg : Sound (g.σ.mem j)) {m' o}
    (e : outcome T Nm vk j b y g = .moves m' (some o)) (hm : ¬ Meets T Nm vk j b y g) :
    ∃ s, m'.last = some s ∧ Back y.2.2.1 T g.known (g.σ.mem j) j m' o s := by
  have hs := ok.2.1
  have hk : keys st ≤ 2 ^ 14 := hs.2.2.2.2.2.2.2.1
  have n1 := hs.2.1
  have n2 := hs.2.2.1
  have wp := Batch.Proof.width_pos ok.2.2.1
  have pl := Session.Proof.parties_length (st := st)
  have out := post_slices hs e
  obtain ⟨live, rd⟩ := outcome_moves e
  unfold Meets at hm
  simp only [not_or, not_not] at hm
  obtain ⟨m1, -, -, -, m5, m6, -⟩ := hm
  have mark : ∀ l, ∀ z ∈ o.2.2.2 l, y.2.2.1 (.slice (some z)) ∉ (marks y.2.2.1).take 3 := fun l z hz k =>
    m5 ⟨z, k, .inr (.inl ⟨m', o, l, e, hz⟩)⟩
  have went : (g.σ.mem j).went → 0 < keysWidth (st := st) ((g.σ.mem j).squares.getD 0) := fun k => by
    have : ranks (st := st) ((g.σ.mem j).squares.getD 0) ≠ [] := fun u => live (.inr (.inr (.inr (.inr ⟨k, u⟩))))
    exact Nat.div_pos (by have := List.length_pos_iff.2 this; omega) (by omega)
  have valid := Twins.valid_joins (h := y.2.2.1) (T := T) (Nm := Nm) (vk := vk) (known := g.known) (m := g.σ.mem j)
    (t := g.trail j) (j := j) (y := y) (n := g.σ.mem j) hb (contexts T Nm vk g.known (g.σ.mem j) (g.trail j) j b y)
  have fr : (g.σ.mem j).last ≠ some .reveal → fresh T Nm vk j b y g = made o := fun k => by
    unfold fresh
    dsimp only
    rw [if_neg k, e]
  have me : ((proc G j).me : F) = j := ZMod.natCast_zmod_val j
  have rk := hg.ranks.went
  have sq := hg.squared
  rcases round_cases rd with ⟨-, -, k, -⟩ | ⟨k, -⟩ | ⟨n, s, u, ps, sl, mv, rfl, k⟩
  · cases k
  · cases k
  obtain rfl := Option.some.inj k
  refine ⟨s, rfl, ?_⟩
  clear rd e
  change Twins.Valid G (joinsIn (host y).plan (g.σ.mem j) (view (host y).plan (g.σ.mem j) (inboxOf T Nm vk j b y g)).1) at valid
  obtain ⟨sn, tw, en⟩ := split_noted (host y).plan (g.σ.mem j) (inboxOf T Nm vk j b y g)
  rw [en] at mv
  generalize (view (host y).plan (g.σ.mem j) (inboxOf T Nm vk j b y g)).1 = X at mv valid
  generalize (host y).tablesOf (g.σ.mem j) (inboxOf T Nm vk j b y g) = H at mv
  generalize fresh T Nm vk j b y g = L at fr m6
  generalize g.σ.mem j = m at *
  have void {n : Member F (τ G)} {k} : Back y.2.2.1 T g.known m j { n with last := some .decide }
      (k, .decide none, fun _ => none, fun _ => none) .decide :=
    assemble hs rfl [] [] rfl rfl (.inl rfl) nofun (by decide) fun r a _ _ => by
      unfold bodyAt bodyOf; dsimp only; rw [if_pos ⟨rfl, rfl⟩]; rfl
  cases mv
  case voidJoin => exact void
  case voidState => exact void
  case voidGather => exact void
  case join =>
    refine assemble hs rfl [] (ofBlock (n := 1568) _) rfl rfl (.inl rfl) (ofBlock_lt _) (by rw [ofBlock_length]; decide)
      fun r a _ _ => ?_
    unfold bodyAt bodyOf
    dsimp only
    rw [if_pos ⟨ofBlock_length _, valid_key ok _⟩]
    exact congrArg Body.join (toBlock_ofBlock _)
  case deal hl _ _ hn =>
    subst hn
    generalize hJ : joinsIn (host y).plan { m with seen := sn, twice := tw } X = J at *
    replace valid : Twins.Valid G J := hJ ▸ valid
    generalize hf : frameOf (host y).plan { m with seen := sn, twice := tw, joins := some J } = f at *
    have f1 : f.active = committee st \ m.out := by rw [← hf]; exact active_host _
    have f2 : f.joins = J := by rw [← hf]; rfl
    generalize _root_.Seed.Phase.seedOf (host y).plan ((host y).env j) { m with seen := sn, twice := tw } = sd at *
    have shape := fun l p => parts_shape (y := y) (H := H) (fr := f) (i := j) (s := sd) (l := l) (p := p)
      fun l ek k => (valid l ek (f2 ▸ k)).2
    obtain ⟨ps, hps⟩ : ∃ ps : F → Option (_root_.Seed.Phase.Part F (frame G).toCore.τ), ps = parts (host y).plan H f j sd :=
      ⟨_, rfl⟩
    obtain ⟨d, hd⟩ : ∃ d : Dealing F (types st), d = dealing (host y).plan H f j sd := ⟨_, rfl⟩
    have d1 : ∀ l, d.1 l = y.2.2.1 (.part (ps l)) := fun l => by rw [hd, hps]; rfl
    have inp {l} (k : l ∈ f.active) : l ∈ parties st := List.mem_toFinset.1 (Finset.mem_sdiff.1 (f1 ▸ k)).1
    rw [fr (by rw [show m.last = _ from hl]; nofun)] at m6
    refine assemble hs rfl ((parties st).map (dealing (host y).plan H f j sd).1) (packF _) ?_ rfl
      (.inr ⟨by rw [List.length_map, pl], by decide⟩) (packF_lt _)
      ((packed_lt (Batch.Proof.responses_length ..).le (by omega)).trans (by norm_num)) fun r a k _ => ?_
    · refine (List.map_map ..).trans (List.map_congr_left fun l hl' => ?_)
      rw [← hd, d1]
      show y.2.2.1 (partIn _ m _) = _
      rw [partIn, if_pos (.inr (.inl hl)), hps]
      refine congrArg (fun u => y.2.2.1 (.part u)) ?_
      show partUp (List.filterMap (parts (host y).plan H f j sd) (parties st) ++ g.known) (committee st \ m.out).card
        (partBytes (committee st \ m.out).card ((parts (host y).plan H f j sd l).map fun p => (ctBytes p.1, p.2))) = _
      rcases w : parts (host y).plan H f j sd l with _ | ⟨c, z⟩
      · exact if_pos rfl
      obtain ⟨-, ⟨x, rfl⟩, w2⟩ := shape l _ w
      rw [Option.map_some, ctBytes_some]
      exact partUp_made w2 (List.mem_filterMap.2 ⟨l, hl', w⟩) fun p hp p' hp' c =>
        by_contra fun u => m6 ⟨p, hp, p', hp', u, c⟩
    · have ar : activeOf st (bare r) = f.active := by rw [f1, activeOf, show (bare r).out = _ from k (.inl rfl)]
      unfold bodyAt
      rw [Batch.Proof.read_deal (H := plain y.2.2.1) hs d (fun l hl' => ?_)
        (by rw [ar, hd]; exact dealing_off) _ (by rw [hd]) (by
          rw [ar, f1]
          refine Eq.trans ?_ (congrArg (fun i => packF (responses (st := st) (committee st \ m.out) i d).flatten) me)
          rw [hd]; rfl)]
      · rw [hd]; rfl
      · rw [d1, hps]
        rcases w : parts (host y).plan H f j sd l with _ | p
        · rfl
        · exact absurd (inp (shape l p w).1) hl'
  case state =>
    refine assemble hs rfl [] _ rfl rfl (.inl rfl) (fun v hv => ?_) ?_ fun r a k _ => ?_
    · obtain ⟨l, -, hv⟩ := List.mem_flatMap.1 hv
      split at hv
      · rcases List.mem_cons.1 hv with rfl | hv
        · split <;> decide
        · exact bytesOf_lt _ v hv
      · rcases List.mem_cons.1 hv with rfl | hv
        · decide
        · rw [List.eq_of_mem_replicate hv]; decide
    · refine (Session.Proof.Params.flat_len (c := 49) fun l _ => ?_).trans_lt ?_
      · split
        · rw [List.length_cons, Log.Proof.bytesOf_length]
        · rfl
      · rw [Session.Proof.rising_length]
        exact (Nat.mul_le_mul_left 49 ((Finset.card_le_univ _).trans_eq (ZMod.card 3329))).trans_lt (by norm_num)
    · refine congrArg (fun u : Got F (types st) => bodyUp y.2.2.1 a j u.1) (Batch.Proof.read_state (H := plain y.2.2.1)
        (π := proc G j) (π' := proc G 0) (Batch.Proof.active_congr (k (.inr rfl))) _ (fun l hl => ?_) [] none)
      show _root_.Seed.Phase.statement (host y).plan H ((host y).env j) { m with seen := sn, twice := tw } X l = none
      rw [_root_.Seed.Phase.statement, _root_.Seed.Phase.receive, if_pos (by rw [active_host]; exact hl)]; rfl
  case spread hl _ =>
    replace hl : m.last = some .state := hl
    have w : m.went = false := by
      rw [Bool.eq_false_iff]; intro k; have := (rk.1 k).1; rw [Member.rank, hl] at this; exact absurd this (by decide)
    exact assemble hs rfl _ [] ((List.map_map ..).trans (List.map_congr_left fun l _ => part_slice (by rw [hl]; nofun)
      (by rw [hl]; nofun) (by rw [hl]; nofun) (by rw [w]; rfl) wp le_rfl _ fun _ _ c k => absurd c.isLt (not_lt.2 k))) rfl
      (.inr ⟨by rw [List.length_map, pl], by decide⟩) nofun (by decide) fun r a _ _ => spread_back m1 mark hs out r a
  case gather =>
    generalize (if _root_.Seed.Phase.AllCame (host y).plan ((host y).env j) { m with seen := sn, twice := tw } X then _
      else _) = x
    refine assemble hs rfl [] _ rfl rfl (.inl rfl) ?_ ?_ fun r a _ _ => ?_
    · rcases x with _ | ⟨d, z⟩
      · nofun
      · exact List.forall_mem_append.2 ⟨bytesOf_lt d, (slice_lt hs _ z).1⟩
    · rcases x with _ | ⟨d, z⟩
      · exact Nat.pos_of_ne_zero (by norm_num)
      · have := (slice_lt hs (width st) z).2
        show (Log.bytesOf d ++ sliceBytes (width st) z).length < _
        rw [List.length_append, Log.Proof.bytesOf_length]; omega
    · exact congrArg (fun u : Got F (types st) => bodyUp y.2.2.1 a j u.1) (Batch.Proof.read_gather (H := plain y.2.2.1)
        (π := proc G j) (π' := proc G 0) wp x [] none)
  case go =>
    refine assemble hs rfl [] (Log.bytesOf _) rfl rfl (.inl rfl) (bytesOf_lt _) (digest_lt _) fun r a _ _ => ?_
    unfold bodyAt bodyOf
    dsimp only
    rw [if_neg fun k => ?_, if_pos ⟨rfl, Log.Proof.bytesOf_length _⟩]
    · exact congrArg (fun u => Body.decide (some u))
        ((congrArg (Session.digIn · 0) (List.append_nil _).symm).trans (Batch.Proof.digIn_bytes _ []))
    · have := (congrArg List.length k.2).symm.trans (Log.Proof.bytesOf_length _); cases this
  case reveal =>
    generalize _root_.Seed.Phase.seedOf (host y).plan ((host y).env j) { m with seen := sn, twice := tw } = sd
    refine assemble hs rfl [] (Session.keyBytes sd) rfl rfl (.inl rfl) (fun v hv => ?_) (by
      rw [Session.keyBytes, List.length_ofFn]; decide) fun r a _ _ => ?_
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hv; exact (sd i).isLt
    · unfold bodyAt bodyOf
      dsimp only
      rw [if_pos (show (Session.keyBytes sd).length = 32 from List.length_ofFn)]
      exact congrArg Body.reveal (Session.Proof.Params.keyIn_of fun n => by
        rw [Nat.zero_add]; exact Session.Proof.Params.ofFn_at' (fun i => (sd i).val) n)
  case digits =>
    refine assemble hs rfl [] (packF (List.ofFn (n := keys st * 44) _)) rfl rfl (.inl rfl) (packF_lt _)
      ((packed_lt List.length_ofFn.le (by omega)).trans (by norm_num)) fun r a _ _ => ?_
    unfold bodyAt bodyOf
    dsimp only
    rw [Batch.Proof.unpackF_packF' List.length_ofFn, Option.map_some, Option.getD_some]
    exact congrArg Body.digits (funext fun l => Session.Proof.Params.getD_of (Session.Proof.Params.ofFn_at' _ l))
  case spreadKeys W v z hl _ _ ez =>
    replace hl : m.last = some .digits := hl
    replace ez : m.squares = some z := ez
    have w : m.went = true := rk.2 (by rw [Member.rank, hl]; decide)
    have zero : ∀ l, ∀ x ∈ _root_.Seed.Phase.keyList (host y).plan ((host y).env j) { m with seen := sn, twice := tw } z
        (W 0) v l, ∀ c, keysWidth (st := st) z ≤ c.val → x c = 0 := fun l => by
      unfold _root_.Seed.Phase.keyList
      cases ((host y).env j).tails
      · nofun
      · exact Batch.Proof.keys_zero (H := G.base) (γ := ground G) 0 0 _ z (W 0) _ l
    generalize _root_.Seed.Phase.keyList (host y).plan ((host y).env j) { m with seen := sn, twice := tw } z (W 0) v = sl
      at zero mark out ⊢
    cases ((host y).env j).tails
    · exact assemble hs rfl [] [] rfl rfl (.inl rfl) nofun (by decide) fun r a _ _ => rfl
    exact assemble hs rfl _ [] ((List.map_map ..).trans (List.map_congr_left fun l _ => part_slice (by rw [hl]; nofun)
      (by rw [hl]; nofun) (by rw [hl]; nofun) (by rw [w]; rfl) (went w) (Batch.Proof.keysWidth_le _) _
      (by rw [ez]; exact zero l))) rfl (.inr ⟨by rw [List.length_map, pl], by decide⟩) nofun (by decide)
      fun r a _ _ => keys_back m1 mark hs out r a
  case gatherKeys hl =>
    replace hl : m.last = some .spreadKeys := hl
    have w : m.went = true := rk.2 (by rw [Member.rank, hl]; decide)
    obtain ⟨z, ez⟩ := Option.isSome_iff_exists.1 (sq w)
    refine assemble hs rfl [] (sliceBytes (keysWidth (st := st) (m.squares.getD 0)) _) rfl rfl (.inl rfl) (slice_lt hs ..).1 ((slice_lt hs ..).2.trans (by norm_num))
      fun r a _ k => ?_
    unfold bodyAt bodyOf
    dsimp only
    rw [show (bare r).squares.getD 0 = m.squares.getD 0 from k rfl]
    refine congrArg Body.gatherKeys (Batch.Proof.slice_back (went w) (Batch.Proof.keysWidth_le _) _ fun x hx c hc => ?_)
    obtain ⟨W, hW, rfl⟩ := Option.map_eq_some_iff.1 hx
    replace hW : decCol st m.squares _ = some W := hW
    rw [ez] at hW hc
    obtain ⟨V, hV, rfl⟩ := Option.map_eq_some_iff.1 hW
    exact List.getD_eq_default _ _ (((Session.Proof.Params.decode_sound hV).1 0).trans_le hc)
  case «show» =>
    refine assemble hs rfl [] (Log.bytesOf _) rfl rfl (.inl rfl) (bytesOf_lt _) (digest_lt _) fun r a _ _ => ?_
    exact congrArg Body.show ((congrArg (Session.digIn · 0) (List.append_nil _).symm).trans (Batch.Proof.digIn_bytes _ []))

end Refine.Seed.BatchTop.Proof.Cells

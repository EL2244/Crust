import Gyre.Party.Witness.HonestWin
/-! # Control: the game on bytes can be won under a key that was made beside a corrupt party

The toy world of `HonestToy` at 3 of 5. The fifth party is corrupt and sends nothing. -/
noncomputable section
namespace Gyre.Party.Witness.Corrupt
open Common Classical
open Gyre.Circuit (keyPrepare keyFinish)

def setupW (w : Bool) : Engine.Setup := { Witness.setupW w with N := 5, C := {4} }
def seeds : Fin 5 → Seed := fun j _ => byte (j + 1)
def me (i : ℕ) : Identity := identity (setupW false) toy seeds i []
def link (i : ℕ) : Bytes := List.ofFn (Circuit.nth seeds (i - 1))
def committee : Committee := ⟨1, 3, zeros 32, zeros 64, zeros 64, (upTo 5).map fun i => List.replicate 2592 (byte i),
  (upTo 5).map fun i => List.replicate 64 (byte i) ++ zeros 1504 ++ zeros sigBytes⟩
def keyTask (w : Bool := false) : Task := ⟨.keygen, committee, none, 0, 0, w, none⟩
variable (H : Bytes → Out) (E : Rho → Mat) {Ends : Rho → Prop} (τ : ℕ → Fq)
theorem link_eq {i : ℕ} (h : i ∈ upTo 5) : link i = List.replicate 64 (byte i) := by
  obtain ⟨h1, h2⟩ := mem_upTo.1 h
  rw [link, Circuit.nth, dif_pos (show i - 1 < 5 by omega)]
  simp [seeds, Nat.sub_add_cancel h1]
theorem linkKey_eq {i : ℕ} (h : i ∈ upTo 5) : committee.linkKey i = List.replicate 64 (byte i) ++ zeros 1504 := by
  rw [Committee.linkKey, committee, getD_upTo _ h, List.take_left' (by simp only [zeros, List.length_append, List.length_replicate])]
theorem byte_inj {i j : ℕ} (hi : i ∈ upTo 5) (hj : j ∈ upTo 5) (e : byte i = byte j) : i = j := by
  have := congrArg Fin.val e
  rwa [val_byte (by have := (mem_upTo.1 hi).2; omega), val_byte (by have := (mem_upTo.1 hj).2; omega)] at this
theorem valid : committee.Valid (world τ) := by
  refine ⟨le_rfl, le_rfl, by decide, by decide, rfl, (List.nodup_range' ..).map_on fun i hi j hj e => byte_inj hi hj ?_,
    (List.nodup_range' ..).map_on fun i hi j hj e => byte_inj hi hj ?_, fun i hi => ⟨?_, ?_, trivial, by decide, trivial⟩⟩
  · exact (List.cons.inj (show byte i :: List.replicate 2591 _ = byte j :: List.replicate 2591 _ from e)).1
  · rw [linkKey_eq hi, linkKey_eq hj] at e
    exact (List.cons.inj (show byte i :: (List.replicate 63 _ ++ _) = byte j :: (List.replicate 63 _ ++ _) from e)).1
  · rw [committee, getD_upTo _ (n := 5) hi, List.length_replicate]
  · rw [committee, getD_upTo _ (n := 5) hi]; simp only [zeros, List.length_append, List.length_replicate]
theorem works {x : Task} (i : ℕ) (purpose : String) (h : (text purpose).length ≤ 255) (what : Bytes) :
    Works (world τ) x me link fresh i purpose what := fun _ =>
  ⟨⟨h, trivial⟩, by simp only [Identity.sign, oracles, if_pos h, toy, zeros, List.length_replicate]⟩
theorem committed {x : Task} (h : x.who = committee) (v : x.Valid (world τ)) : Committed (world τ) x me link fresh (upTo 4) := by
  refine ⟨v, ⟨by rw [h]; decide, by rw [h]; decide⟩, fun i hi => ?_, fun i _ l _ _ => ⟨_, _, rfl, List.length_replicate .., rfl⟩, fun i _ => works τ i _ (by decide) _⟩
  have h5 : i ∈ upTo 5 := mem_upTo.2 (by have := mem_upTo.1 hi; omega)
  rw [h]
  refine ⟨?_, by rw [link_eq h5, ← Witness.link_eq hi, kemSeed_eq τ hi, linkKey_eq h5]; rfl⟩
  rw [committee, getD_upTo _ (n := 5) h5]
  show _ = List.replicate 2592 (((link i).take 32).headD 0)
  rw [link_eq h5]; rfl
theorem key_valid (w : Bool := false) : (keyTask w).Valid (world τ) := ⟨valid τ, by simp [keyTask], by simp [keyTask], by simp [keyTask], by simp [keyTask],
  fun _ => ⟨rfl, rfl⟩, nofun⟩
theorem clear_same (x B) : clear (world τ) x link fresh B = clear (world τ) x Witness.link fresh B := by
  have key (k k' sid i l) : (world τ).dealtKey k sid i l = (world τ).dealtKey k' sid i l := by
    simp only [oracles, Table.at, table]
    split_ifs <;> rfl
  refine congrArg (tape _ · _) (List.map_congr_left fun i _ => congrArg (through _ · _ _) (List.map_congr_left fun l _ => ?_))
  rw [key]
section
variable (assemble : Bytes → Bytes → Vec 5 Fq → Vec 6 (ZMod 16) → Option Bytes)
/-- The run of the toy world in which the four honest parties generate a key. -/
theorem key_run (hE : ∀ rho, Ends rho) (w : Bool := false) : let O := world fun _ => Engine.Witness.low
    ∃ c xs n s rs, start O (keyTask w) me link fresh (fun _ => none) (upTo 4) = some (c, xs) ∧
      let r := drive O H E Ends decoder assemble me n c xs
      (r.1 = .key s [1, 2, 3, 4] rs ∧ Made E s) ∧ ∀ i ∈ [1, 2, 3, 4], ∃ y ∈ (r.2.2 i).stored, y.1.sharing = s ∧ y.1.party = i := by
  intro O
  obtain ⟨c, xs, st, hl, h⟩ := generates (O := O) (H := H) (E := E) (Ends := Ends) (dec := decoder) (assemble := assemble) (keyTask w) me link fresh _ (sound _) keeps rfl (committed _ rfl (key_valid _ w))
  obtain ⟨b1, b2, b3⟩ := start_batch (sound _) st
  replace hl : c.batch.listed = upTo 4 := hl
  have len : c.batch.len = 7260 := b3.trans (by
    show (2944 + 11544) ⌈/⌉ ((if Kind.keygen = .sign then _ else 3) - 1) + 16 = 7260
    simp [Nat.ceilDiv_eq_add_pred_div])
  obtain ⟨n, -, h⟩ := (h fun i _ => works _ i _ (by decide) _).resolve_left (not_zero _ _ _ (.inr (not_coin (shape_keygen E _).1)))
  obtain ⟨o, k, e, -⟩ := Engine.Witness.key_fits
  have e' : (fun t : Fin 11544 => clear O (keyTask w) link fresh c.batch (2944 + t)) = fun _ => Engine.Witness.low :=
    funext fun t => (congrFun (clear_same _ _ _) _).trans <| clear_eq _ _ hl b2 b1 (by omega) (by omega)
  rw [e', e] at h
  dsimp only at h
  rw [if_pos (hE _), hl] at h
  obtain ⟨-, s, h1, h2, ⟨P, -, hP⟩, hk⟩ := h
  obtain ⟨k', hk'⟩ := good_key E e
  have good : Made E s := ⟨k', h1.trans (congrArg Prod.fst hk'), h2.trans (congrArg Prod.snd hk')⟩
  obtain ⟨rs, hk⟩ := hk fun i _ => works _ i _ (by decide) _
  refine ⟨c, xs, n, s, rs, st, ⟨hk, good⟩, fun i hi => ?_⟩
  obtain ⟨y, hy, e⟩ := Option.map_eq_some_iff.1 (hP i hi)
  exact ⟨y, hy, by rw [e], by rw [e]⟩
end
/-- The member `x` has ended, with the share that it shows on the disk of party `i`, or it is the party's process and has stored nothing. -/
def Holds {τ H E Ends w} (s : State (toyMachine H E τ Ends w)) (i : ℕ) (x : Member) : Prop := (Over x ∧ ∀ a ∈ x.stored, (i, a.1) ∈ s.disk) ∨
  (s.procs[i - 1]? = some (i, .keygen, x) ∧ x.stored = none ∧ s.disk.find? (·.1 = i) = none)
abbrev Played (Ends : Rho → Prop) (w : Bool) (s : State (toyMachine H E τ Ends w)) : Prop := Reach (setupW w) toy (table τ) _ seeds seeds s
variable {H E τ} {w : Bool}
theorem honest {i : ℕ} (h : i ∈ upTo 4) : Honest (setupW w) i :=
  have := mem_upTo.1 h; ⟨⟨i - 1, by show _ < 5; omega⟩, fun e => by have := congrArg Fin.val (Finset.mem_singleton.1 e); simp at this; omega, by show i = i - 1 + 1; omega⟩
theorem among {i : ℕ} (h : Honest (setupW w) i) : i ∈ upTo 4 := by
  obtain ⟨j, hj, rfl⟩ := h
  have lt : j.val < 5 := j.2
  have : j.val ≠ 4 := fun e => hj (Finset.mem_singleton.2 (Fin.ext e))
  exact mem_upTo.2 (by omega)
theorem identity_eq (w : Bool) (i : ℕ) : identity (setupW w) toy seeds i [] = me i :=
  identity_of (p := setupW w) (p' := setupW false) (ids := seeds) (ids' := seeds) rfl []
theorem deliver_one {s} (hs : Played H E τ Ends w s) {i x} (hi : 1 ≤ i) (h : Holds s i x) {b : Bytes} (short : b.length < 2 ^ 62) :
    ∃ s', Played H E τ Ends w s' ∧ Holds s' i (Member.step (world τ) H E Ends { x with stored := none } (some (me i)) b).2 ∧ ∀ j y, 1 ≤ j → j ≠ i → Holds s j y → Holds s' j y := by
  rcases h with h | ⟨h1, h2, h3⟩
  · have k := (step_kept (O := world τ) (H := H) (E := E) (Ends := Ends) { x with stored := none } (some (me i)) b).2 h.1
    exact ⟨s, hs, .inl ⟨k.2, by rw [k.1]; nofun⟩, fun _ _ _ _ h => h⟩
  rw [show ({ x with stored := none } : Member) = x by rw [← h2]]
  have k := (step_kept (O := world τ) (H := H) (E := E) (Ends := Ends) x (some (me i)) b).1 h2
  have long := short.not_ge
  generalize hy : x.step (world τ) H E Ends (some (me i)) b = y at k ⊢
  let s' : State (toyMachine H E τ Ends w) :=
    { s with procs := s.procs.set (i - 1) (i, .keygen, { y.2 with stored := none })
             disk := s.disk ++ y.2.stored.toList.map (i, ·.1) }
  have e : answer (setupW w) toy (table τ) _ seeds seeds (.deliver (i - 1) b) s = pure (y.2.stored.elim y.1 (pure ·.2), s') := by
    have e : (machine (world τ) H E Ends w).step x (identity (setupW w) toy seeds i []) b = y := by rw [identity_eq]; exact hy
    simp only [answer, if_neg long, h1, Option.elim_some, h3, s', e]; rfl
  refine ⟨s', .move (.deliver (i - 1) b) (_, s') hs (e ▸ mem_pure _), ?_, fun j z hj ne h => ?_⟩
  · cases st : y.2.stored with
    | some a => exact .inl ⟨k.resolve_left (by simp [st]), by simp [s', st]⟩
    | none =>
      refine .inr ⟨?_, st, by simpa [s', st] using h3⟩
      refine (List.getElem?_set_self (List.getElem?_eq_some_iff.1 h1).1).trans ?_
      rw [← st]
  · refine h.imp (fun ⟨o, h⟩ => ⟨o, fun a m => List.mem_append_left _ (h a m)⟩) fun ⟨g1, g2, g3⟩ => ⟨(List.getElem?_set_ne (by omega)).trans g1, g2, ?_⟩
    rw [List.find?_append, g3]
    cases y.2.stored <;> simp [ne.symm]
variable {dec assemble}
theorem play_round {s} (hs : Played H E τ Ends w s) {c : Lead} {xs} (h : ∀ i ∈ upTo 4, Holds s i (xs i)) :
    ∃ s', Played H E τ Ends w s' ∧ ∀ i ∈ upTo 4, Holds s' i ((round (world τ) H E Ends dec assemble me c xs).2.2 i) := by
  generalize hz : (round (world τ) H E Ends dec assemble me c xs).2.2 = zs
  have form (i) : zs i = xs i ∨ ∃ b : Bytes, b.length < 2 ^ 62 ∧
      zs i = (Member.step (world τ) H E Ends { xs i with stored := none } (some (me i)) b).2 := hz ▸ round_member me c xs i
  have all : ∀ n ≤ 4, ∃ s', Played H E τ Ends w s' ∧ ∀ i ∈ upTo 4, Holds s' i (if i ≤ n then zs i else xs i) := by
    intro n hn
    induction n with
    | zero => exact ⟨s, hs, fun i hi => by rw [if_neg (by have := mem_upTo.1 hi; omega)]; exact h i hi⟩
    | succ n ih =>
      obtain ⟨s', p, h'⟩ := ih (by omega)
      have own := h' (n + 1) (mem_upTo.2 ⟨by omega, hn⟩)
      rw [if_neg (by omega)] at own
      obtain ⟨s'', p', a, b⟩ : ∃ s'', Played H E τ Ends w s'' ∧ Holds s'' (n + 1) (zs (n + 1)) ∧
          ∀ j y, 1 ≤ j → j ≠ n + 1 → Holds s' j y → Holds s'' j y := by
        rcases form (n + 1) with e | ⟨b, l, e⟩ <;> rw [e]
        · exact ⟨s', p, own, fun _ _ _ _ h => h⟩
        · exact deliver_one p (by omega) own l
      refine ⟨s'', p', fun i hi => ?_⟩
      by_cases e : i = n + 1
      · rw [e, if_pos le_rfl]; exact a
      · rw [show (if i ≤ n + 1 then zs i else xs i) = if i ≤ n then zs i else xs i by split_ifs <;> first | rfl | omega]
        exact b i _ (mem_upTo.1 hi).1 e (h' i hi)
  obtain ⟨s', p, h'⟩ := all 4 le_rfl
  exact ⟨s', p, fun i hi => by have := h' i hi; rwa [if_pos (mem_upTo.1 hi).2] at this⟩
theorem play_drive (n : ℕ) : ∀ {s}, Played H E τ Ends w s → ∀ {c : Lead} {xs}, (∀ i ∈ upTo 4, Holds s i (xs i)) →
    ∃ s', Played H E τ Ends w s' ∧ ∀ i ∈ upTo 4, Holds s' i ((drive (world τ) H E Ends dec assemble me n c xs).2.2 i) := by
  induction n with
  | zero => exact fun hs _ _ h => ⟨_, hs, h⟩
  | succ n ih =>
    intro s hs c xs h
    obtain ⟨s', p, h'⟩ := play_round (dec := dec) (assemble := assemble) (c := c) hs h
    rw [drive]
    split
    · next e => rw [e] at h'; exact ih p h'
    · exact ⟨s', p, h'⟩
theorem play_links (n : ℕ) (hn : n ≤ 4) : Played H E τ Ends w ⟨(upTo n).reverse, none, [], [], []⟩ := by
  induction n with
  | zero => exact .start
  | succ n ih =>
    have m := mem_sample (fun v => ((pure (linkRecord (world τ) (identity (setupW w) toy seeds (n + 1) ((List.ofFn v).take 32)) (link (n + 1)) []) :
      Except Abort Bytes), (⟨(n + 1) :: (upTo n).reverse, none, [], [], []⟩ : State (toyMachine H E τ Ends w)))) 0
    rw [show (upTo (n + 1)).reverse = (n + 1) :: (upTo n).reverse by simp [upTo, List.range'_concat, add_comm]]
    refine .move (.link (n + 1) []) (pure (linkRecord (world τ) (identity (setupW w) toy seeds (n + 1) ((List.ofFn (0 : Seed)).take 32))
      (link (n + 1)) []), _) (ih (by omega)) ?_
    simp only [answer]
    rw [if_pos ⟨honest (mem_upTo.2 ⟨by omega, hn⟩), by simp [mem_upTo], by simp⟩]
    exact m
theorem play_joins {z : ℕ → Member × Bytes} (hz : ∀ i ∈ upTo 4, join (world τ) (me i) (keyTask w) i (link i) none (fresh i) = some (z i))
    (n : ℕ) (hn : n ≤ 4) :
    Played H E τ Ends w ⟨(upTo 4).reverse, some committee, (upTo n).map fun i => (i, .keygen, (z i).1), [], []⟩ := by
  induction n with
  | zero =>
    have ok : ∀ i, Honest (setupW w) i → i ∈ (upTo 4).reverse ∧ committee.keys.getD (i - 1) [] = (identity (setupW w) toy seeds i []).vk :=
      fun i h => have hi : i ∈ upTo 4 := among h
        ⟨List.mem_reverse.2 hi, by rw [identity_eq]; exact ((committed τ rfl (key_valid τ)).keys i hi).1⟩
    refine .move (.record committee) (pure [], _) (play_links 4 le_rfl) ?_
    simp only [answer]
    rw [if_pos ⟨trivial, rfl, rfl, rfl, List.length_replicate .., ⟨List.length_replicate, List.length_replicate⟩, ok⟩]
    exact mem_pure _
  | succ n ih =>
    have hi : n + 1 ∈ upTo 4 := mem_upTo.2 ⟨by omega, hn⟩
    refine .move (.join (n + 1) .keygen) (pure (z (n + 1)).2, _) (ih (by omega)) ?_
    simp only [answer]
    rw [if_pos ⟨honest hi, by simp [upTo, setupW, Witness.setupW]; omega⟩]
    have e : (machine (world τ) H E Ends w).join (identity (setupW w) toy seeds (n + 1) []) committee .keygen (n + 1)
      (List.ofFn (Circuit.nth seeds (n + 1 - 1))) none (List.ofFn (0 : Seed)) = some (z (n + 1)) := by
      rw [identity_eq]; exact hz _ hi
    rw [show upTo (n + 1) = upTo n ++ [n + 1] by simp [upTo, List.range'_concat, add_comm], List.map_append]
    refine mem_of_eq _ 0 ?_
    simp only [List.find?_nil, Option.map_none]
    erw [e]; rfl
variable (H E)
theorem ok (w : Bool) : (setupW w).Ok := ⟨show 5 ≤ 128 by decide, show 2 * 1 + 1 ≤ 3 by decide, show 3 ≤ 5 by decide,
  show ({4} : Finset (Fin 5)).card ≤ 1 by decide⟩
theorem coded (w : Bool) : Bridge.CodedFor w (setupW w) := Witness.coded w
theorem game_stores (hE : ∀ rho, Ends rho) (w : Bool := false) : ∃ (p : Engine.Setup) (κ : Fixed) (g : Table) (ids links : Fin p.N → Seed),
    (p.Ok ∧ Bridge.CodedFor w p ∧ 2 ≤ p.T ∧ p.rows ≤ 2 ^ 24 ∧ Bridge.Sizes κ) ∧ (p.T = 3 ∧ p.C.card = 1 ∧ p.f = 1 ∧ ∀ i, Honest p i → i ∈ [1, 2, 3, 4]) ∧
    ∃ s, Reach p κ g (machine (oracles κ g) H E Ends w) ids links s ∧
      ∃ k : Sharing, Made E k ∧ ∀ i ∈ [1, 2, 3, 4], ∃ h : Share, (i, h) ∈ s.disk ∧ h.sharing = k ∧ h.party = i := by
  obtain ⟨c, xs, n, s, rs, st, ⟨-, good⟩, h⟩ := key_run H E (fun _ _ _ _ => none) hE w
  haveI : Nonempty (Member × Bytes) := ⟨(xs 0, [])⟩
  choose! z hz ez using fun i (hi : i ∈ upTo 4) => start_member st hi
  obtain ⟨s', p, h'⟩ := play_drive (dec := decoder) (assemble := fun _ _ _ _ => none) n (play_joins (H := H) (E := E) (w := w) hz 4 le_rfl) (c := c)
    (xs := xs) fun i hi => .inr ⟨by
      have := mem_upTo.1 hi
      simp only [upTo, List.getElem?_map, List.getElem?_range' (show i - 1 < 4 by omega), Option.map_some]
      rw [show 1 + 1 * (i - 1) = i by omega, ez i hi], by
      have := hz i hi
      simp only [join] at this
      split_ifs at this
      rw [ez i hi, ← Option.some.inj this], rfl⟩
  refine ⟨setupW w, toy, _, seeds, seeds, ⟨ok w, coded w, show 2 ≤ 3 by decide, show 2 ^ 23 ≤ 2 ^ 24 by decide, sizes⟩, ⟨rfl, rfl, rfl, fun _ => among⟩, s', p, s, good, fun i hi => ?_⟩
  obtain ⟨y, hy, e⟩ := h i hi
  exact ⟨_, ((h' i hi).resolve_right fun ⟨_, no, _⟩ => by rw [no] at hy; cases hy).2 y hy, e⟩
/-- At 3 of 5 with as many corrupt parties as the bound allows, a forger that searches for a signature wins with positive chance. -/
theorem winnable (hE : ∀ rho, Ends rho) (w : Bool := false) : ∃ (p : Engine.Setup) (κ : Fixed) (𝒜 : Adversary) (NG N Q a F G : ℕ),
    (p.Ok ∧ Bridge.CodedFor w p ∧ 2 ≤ p.T ∧ p.rows ≤ 2 ^ 24 ∧ Bridge.Sizes κ) ∧ p.C.card = p.f ∧ 1 ≤ p.f ∧ Bridge.Bounded 𝒜 Q a F G ∧
    0 < game p κ (fun g => machine (oracles κ g) H E Ends w) H E NG N 𝒜 := by
  obtain ⟨p, κ, g, ids, links, pre, ⟨hT, hC, hf, hH⟩, s, hs, k, ⟨d, e1, e2⟩, held⟩ := game_stores H E hE w
  obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset (s.approved.map (·.2.2)).toFinset
  have sh : Online.Short d.key := Circuit.size_key d
  obtain ⟨x, σ, h⟩ := Online.zero_accepted H (E d.2.2) sh 0 (Online.muOf H (.of (d.2.2, E d.2.2) (image (E d.2.2) d.key)) m)
  have acc := Online.passOut_valid (a := (d.2.2, E d.2.2)) sh (Online.forward sh Online.inRange_zero h).1
  obtain ⟨P, ⟨Q, a, F, G, b⟩, hP⟩ := led hs (.ret (k.name, m, σ)) ((k.name, m, σ), s) ⟨0, 0, 0, 0, fun _ => ⟨trivial, trivial, trivial, trivial⟩⟩
    ((PMF.mem_support_pure_iff ..).2 rfl)
  refine ⟨p, κ, fun _ => P, s.born.length, (s.opened.map (·.2.2.2)).sum, Q, a, F, G, pre, hC.trans hf.symm, hf.ge, b, ?_⟩
  rw [Seeds.real_eq]
  refine ENNReal.toReal_pos ?_ (mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => ind_le_one _)
  refine Engine.Witness.mean_ne_zero (a := g) (PMF.mem_support_uniformOfFintype _) <| Engine.Witness.mean_ne_zero (a := ids) (PMF.mem_support_uniformOfFintype _) <|
    Engine.Witness.mean_ne_zero (a := links) (PMF.mem_support_uniformOfFintype _) <| Engine.Witness.mean_ne_zero hP ?_
  rw [ind_pos]; · exact one_ne_zero
  obtain ⟨-, hon, nd⟩ := single H E hs
  obtain ⟨h1, m1, k1, -⟩ := held 1 (by simp)
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (xs := s.disk) (p := fun x => decide (((machine (oracles κ g) H E Ends w).sharing x.2).name = k.name))).2
    ⟨_, m1, by simp [machine, k1]⟩)
  have my := List.mem_of_find?_eq_some hy
  obtain ⟨h2, m2, k2, -⟩ := held y.1 (hH _ (hon y my))
  have : y = (y.1, h2) := List.inj_on_of_nodup_map nd my m2 rfl
  have ky : (machine (oracles κ g) H E Ends w).sharing y.2 = k := by rw [this]; exact k2
  refine ⟨y, hy, ?_⟩
  simp only [ky]
  refine ⟨?_, ?_, le_rfl, le_rfl⟩
  · rw [e1, e2]; erw [acc]; exact Env.law_pure _ _
  · have : Finset.univ.filter (fun j : Fin p.N => (j.val + 1, (k.rho, k.t), m) ∈ s.approved) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun j _ hj => hm (List.mem_toFinset.2 (List.mem_map.2 ⟨_, hj, rfl⟩))
    rw [this, hC, hT]; simp
end Gyre.Party.Witness.Corrupt

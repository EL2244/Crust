import Block.Late.Statement.Joined
import Block.Joined.Proof.Toss.Top
/-! # Toss 1 becomes the trusted coin, with late notes -/
noncomputable section
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false
namespace Block.Late.Joined.Toss
open Common Common.Threshold Common.Hop Moulin Classical
open MoulinBlock.Engine (Crs Trapdoor World simulator hybrid inTop Signs Sent Got Halt answer_reply answer_reply_idle settle_eq)
open MoulinBlock.Engine.Toss
open Block.Joined
open Block.Joined.Toss
open Block.Joined.Layout (signsOf overwrite)
open scoped ENNReal
variable [p : Params] {Z : Members} {C : Finset ℕ} {R : ℕ}
section
variable {Q : Caps}
variable {x : Move (Block.scheme Q)} {w : St Q Z C R} {y : (face Q Z C R).Q}
theorem late_bare (hx : Unasked x) (g : Config (Block.scheme Q)) :
    (fun r => (r.1, plain r.2)) <$> answer Q x g = answer Q x (plain g) := by
  cases x
  case step i n y => exact map_of (model_bare (x := .step i n y) trivial g) fun ⟨r, _⟩ => by cases r <;> rfl
  all_goals exact model_bare hx g
theorem late_grows (hx : Unasked x) (g : Config (Block.scheme Q)) : Leaves (fun r => Grows g.shared r.2.shared) (answer Q x g) := by
  cases x
  case step i n y => exact leaves_bind (model_grows (x := .step i n y) trivial g) fun ⟨r, _⟩ h => by cases r <;> exact h
  all_goals exact model_grows hx g
theorem gate_bare (live : Lives) (hx : Coinless x) (g : Config (Block.scheme Q)) :
    (fun r => (r.1, plain r.2)) <$> gate Q live (answer Q) x g = gate Q live (answer Q) x (plain g) := by
  cases x with
  | oracle z => exact late_bare (x := .oracle z) trivial g
  | corrupt i => exact late_bare (x := .corrupt i) trivial g
  | step i n y => simp only [gate]; split_ifs; exacts [late_bare (x := .step i n y) trivial g, rfl]
  | ideal c y => simp only [gate]; split_ifs with ho; exacts [late_bare (unasked hx ho) g, rfl]
theorem gate_grows (live : Lives) (hx : Coinless x) (g : Config (Block.scheme Q)) :
    Leaves (fun r => Grows g.shared r.2.shared) (gate Q live (answer Q) x g) := by
  cases x with
  | oracle z => exact late_grows (x := .oracle z) trivial g
  | corrupt i => exact late_grows (x := .corrupt i) trivial g
  | step i n y => simp only [gate]; split_ifs; exacts [late_grows (x := .step i n y) trivial g, .refl _]
  | ideal c y => simp only [gate]; split_ifs with ho; exacts [late_grows (unasked hx ho) g, .refl _]
theorem answer_forget (hx : Calm (prep w).coins y) :
    (fun r => (r.1, forget r.2)) <$> (drawn Q true Z C R).answer y w = (drawn Q false Z C R).answer y (forget w) := by
  rcases y with x | y
  · exact map_of (gate_bare _ (coinless hx) _) fun _ => rfl
  · exact Block.Joined.Toss.answer_forget (y := .inr y) hx
theorem answer_keeps (hx : Calm (prep w).coins y) : Leaves (fun r => (prep r.2).coins = (prep w).coins ∧
    (prep w).joined ⊆ (prep r.2).joined) ((drawn Q true Z C R).answer y w) := by
  rcases y with x | y
  · exact leaves_map (gate_grows w.1.2 (coinless hx) w.1.1)
  · exact Block.Joined.Toss.answer_keeps (y := .inr y) hx
theorem answer_join {i c old : ℕ} : Leaves (fun r => (∃ y ∈ r.1, .token () ∈ y.2) → c ∈ (prep r.2).joined)
    ((drawn Q true Z C R).answer (.inl (.step i c (.inl (.other (.coin c old))))) w) := by
  refine leaves_map (leaves_ite (fun _ => leaves_map (leaves_ite (fun h => ?_) ?_)) ?_)
  · refine leaves_bind (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun u _ =>
      leaves_bind (step_join h.1 c c old u _ _) fun r hr ⟨_, e, ht⟩ => hr ?_
    cases e
    exact (List.mem_append.1 ht).elim (fun q => (List.mem_filter.1 q).1) nofun
  · rintro ⟨_, ⟨⟩, -⟩
  · rintro ⟨_, ⟨⟩, -⟩
theorem answer_coin {c : ℕ} (h : (prep w).Tosses Q c) :
    (drawn Q true Z C R).answer (.inl (.ideal none (.inl (.coin c)))) w =
      (fun k => (some (some k), setCoins ((prep w).coins ++ [(c, k)]) w)) <$> sample (unif kit.Pub) :=
  Eq.trans (Functor.map_map (fun r : _ × Config (Block.scheme Q) => (r.1, r.2, w.1.2)) (fun r => (r.1, r.2, w.2)) _).symm
    (Block.Joined.Toss.answer_coin h)
end
variable (Q : Caps) (n : ℕ)
def low (b : Bool) (x : (face Q Z C R).Q) (t : Low Q Z C R) : PMF ((face Q Z C R).R x × Low Q Z C R) :=
  (lazyT IdealSigner.Oracle.law ((drawn Q b Z C R).answer x t.1) t.2).map fun r => (r.1.1, (r.1.2 : St Q Z C R), r.2)
theorem low_tracks {L S} (x) (t : Low Q Z C R) (hx : Calm L x) (ht : Kept Q L S t) :
    Tracks (drop Q) (fun _ => Kept Q L S) (low Q true x t) (low Q false x (drop Q t)) := by
  obtain ⟨rfl, hS⟩ := ht
  refine ⟨?_, fun r hr => ?_⟩
  · rw [low, low, drop, ← answer_forget hx]
    erw [lazyT_map, PMF.map_comp, PMF.map_comp]; rfl
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    have := leaves_of_path (answer_keeps hx) y hy
    exact ⟨this.1, hS.trans this.2⟩
/-- The simulator's answer, and that of the simulator with the coin. -/
def simLaw (b : Bool) := under (side (low (Z := Z) (C := C) (R := R) Q b)) (simulator (α := Forgery τ) (rules n)).host
def tossLaw := under (side (low (Z := Z) (C := C) (R := R) Q true)) (tossing Q n).host
theorem simLaw_eq (b x) (u : Sim Z C R × Low Q Z C R) : simLaw Q n b x u =
    (law (low Q b) (MoulinBlock.Engine.answer (rules n) u.1.1.1 (mode Q n u.1) x u.1.2) u.2).map fun r => (r.1.1, (u.1.1, r.1.2), r.2) := by
  refine (congrArg (PMF.map _) ((law_inIdeal _ _ _).trans (law_map _ _ _ _))).trans ?_
  rw [PMF.map_comp]; rfl
variable {Q n} {N : ℕ} {x : Play Q Z C R} {u : Sim Z C R × Low Q Z C R} {β : Type}
theorem simLaw_tracks (hu : Good Q n N u) (hx : Mild Q x u) :
    Tracks (drop2 Q) (fun _ => Good Q n N) (simLaw Q n true x u) (simLaw Q n false x (drop2 Q u)) := by
  have h := law_abs (drop Q) (J := Kept Q (prep u.2.1).coins (prep u.2.1).joined) (low_tracks Q) (asks_mild hu hx) ⟨rfl, subset_rfl⟩
  rw [simLaw_eq, simLaw_eq]
  refine Tracks.map (I := fun r t => Kept Q (prep u.2.1).coins (prep u.2.1).joined t ∧
    MoulinBlock.Engine.Moves (rules n) u.1.1.1 (mode Q n u.1) x u.1.2 r.2) ⟨h.1, fun r hr => ⟨h.2 r hr, moves_of hr⟩⟩
    fun r t ⟨⟨e, hS⟩, hm⟩ => ⟨rfl, ?_, (congrArg _ e).trans hu.count, fun c a ha hb => hS ?_⟩
  · show Inv _ _ _ (prep t.1).coins
    rw [e]
    exact hu.inv.moves first_party (fun _ => rfl) hm hx.reply
  · obtain ⟨a', ha', e'⟩ | ⟨j, e', rfl⟩ := hm.tasks ha
    · exact hu.joined c a' ha' (e' ▸ hb)
    · exact hx.start j _ e' hb
def retoss (c : ℕ) (y : MoulinBlock.Engine.Seen (Z.setup C R) × Sim Z C R × Low Q Z C R) :
    PMF (MoulinBlock.Engine.Seen (Z.setup C R) × Sim Z C R × Low Q Z C R) :=
  (low Q true (.inl (.ideal none (.inl (.coin c)))) y.2.2).map fun k =>
    (y.1, (y.2.1.1, retag (fun z => k.1.join.elim z (overwrite · z)) y.2.1.2), k.2)
theorem tossLaw_reply (c r held off) : tossLaw Q n (.reply c r held off) u = (simLaw Q n true (.reply c r held off) u).bind fun y =>
    if (∃ a ∈ u.1.2.runs[c]?, Opens a.party a.dg) ∧ y.1.isSome then retoss c y else .pure y := by
  refine (congrArg (PMF.map _) (lawWith_seq _ _ _ _)).trans ((PMF.map_bind ..).trans (Eq.trans ?_ (PMF.bind_map ..).symm))
  refine congrArg _ (funext fun y => ?_)
  show PMF.map _ (lawWith _ (if _ then _ else _) _) = if _ then _ else _
  by_cases h : (∃ a ∈ u.1.2.runs[c]?, Opens a.party a.dg) ∧ y.1.1.isSome
  · erw [if_pos h, if_pos h]
    exact (PMF.map_bind ..).trans (congrArg _ (funext fun k => PMF.pure_map ..))
  · erw [if_neg h, if_neg h]
    exact PMF.pure_map ..
theorem tossLaw_eq {x : Play Q Z C R} (hx : Mild Q x u) : tossLaw Q n x u = simLaw Q n true x u := by
  cases x
  case reply c r held off =>
    rw [tossLaw_reply]
    refine Eq.trans (congrArg _ (funext fun y => if_neg fun ⟨⟨a, ha, h⟩, _⟩ => ?_)) (PMF.bind_pure _)
    exact hx.reply c r held off a rfl ha (opens_iff.1 h).1 (opens_iff.1 h).2
  all_goals rfl
theorem mild_tracks {x : Play Q Z C R} (hu : Good Q n N u) (hx : Mild Q x u) :
    Tracks (drop2 Q) (fun _ => Good Q n N) (tossLaw Q n x u) (simLaw Q n false x (drop2 Q u)) :=
  tossLaw_eq hx ▸ simLaw_tracks hu hx
theorem retoss_eq {c : ℕ} (y : MoulinBlock.Engine.Seen (Z.setup C R) × Sim Z C R × Low Q Z C R) (h : (prep y.2.2.1).Tosses Q c) :
    retoss c y = (unif kit.Pub).map fun k =>
      (y.1, (y.2.1.1, retag (overwrite k) y.2.1.2), setCoins ((prep y.2.2.1).coins ++ [(c, k)]) y.2.2.1, y.2.2.2) := by
  rw [retoss, low, answer_coin h]
  erw [lazyT_map, PMF.map_comp, PMF.map_comp]
  exact PMF.map_comp ..
theorem opening_tracks {c r held off} {a : MoulinBlock.Engine.Run (Z.setup C R)} (hu : Good Q n N u) (ha : u.1.2.runs[c]? = some a) (hB : Block a)
    (h0 : a.dg.2 = []) (hN : N < Q.blocks) : Tracks (drop2 Q) (fun y => Good Q n (N + y.isSome.toNat))
      (tossLaw Q n (.reply c r held off) u) (simLaw Q n false (.reply c r held off) (drop2 Q u)) := by
  rw [tossLaw_reply, simLaw_eq, simLaw_eq]
  have still (w : World (Z.setup C R)) (hw : Good Q n N ((u.1.1, w), u.2)) : Tracks (drop2 Q) (fun y => Good Q n (N + y.isSome.toNat))
      ((PMF.pure ((none : MoulinBlock.Engine.Seen _), (u.1.1, w), u.2)).bind fun y =>
        if (∃ a ∈ u.1.2.runs[c]?, Opens a.party a.dg) ∧ y.1.isSome then retoss c y else .pure y) (.pure (none, (u.1.1, w), drop Q u.2)) := by
    rw [PMF.pure_bind, if_neg fun h => nomatch h.2]
    exact .pure (s := ((u.1.1, w), u.2)) hw
  cases hw : a.wait with
  | none =>
    have (b) (t : Low Q Z C R) := congrArg (law (low Q b) · t) (answer_reply_idle (rules n) u.1.1.1 (mode Q n u.1) r held off
      (w := u.1.2) (c := c) fun a' h' => Option.some.inj (ha.symm.trans h') ▸ hw)
    erw [this, this, law_pure, law_pure, PMF.pure_map, PMF.pure_map]
    exact still _ hu
  | some ek =>
    obtain ⟨e, k⟩ := ek
    obtain ⟨rfl, hk⟩ := (hu.inv.zero c a ha hB h0).2 e k hw
    have (b) (t : Low Q Z C R) := congrArg (law (low Q b) · t) (answer_reply (rules n) u.1.1.1 (mode Q n u.1) r held off ha hw)
    erw [this, this]
    have tasks (y) (c' a') (h' : (u.1.2.after (mode Q n u.1) c (u.1.2.heard (mode Q n u.1) a none r off) y).2.runs[c']? = some a')
        (hb : Block.Joined.Toss.Batch a'.dg.1) : c' ∈ (prep u.2.1).joined :=
      have ⟨a'', h1, h2⟩ := after_tasks ha (by rfl) h'
      hu.joined c' a'' h1 (h2 ▸ hb)
    split_ifs with hA
    swap
    · erw [law_pure, law_pure, PMF.pure_map, PMF.pure_map]
      refine still _ ⟨hu.inv.drop ha, hu.count, fun c' a' h' hb => ?_⟩
      obtain ⟨a'', h1, h2⟩ | ⟨j, e, -⟩ := (MoulinBlock.Engine.Moves.refuse (ρ := rules n) (s := u.1.1.1) (μ := mode Q n u.1)
        (r := r) (held := held) (off := off) ha (by rw [hw]; rfl)).tasks h'
      exacts [hu.joined c' a'' h1 (h2 ▸ hb), nomatch e]
    rw [World.fourFor, if_neg nofun, pure_bind, settle_eq, law_map, law_map, law_advance, law_advance]
    simp only [PMF.map_comp]
    conv => enter [4]; rw [← (hk _).redo write_coin, PMF.map_bind]
    erw [PMF.bind_map]
    refine Tracks.draw _ fun y hy => ?_
    show Tracks _ _ (if _ then _ else _) _
    obtain rfl | ⟨m, v, k', rfl, hm, hk'⟩ := (hk _).support _ hy
    · erw [PMF.pure_map, if_neg fun h => nomatch h.2]
      exact .pure (s := ((u.1.1, _), u.2)) ⟨hu.inv.stopped ha hB h0 hw hA, hu.count, tasks _⟩
    · erw [if_pos (And.intro (by exact ⟨a, ha, opens_iff.2 ⟨hB, h0⟩⟩) (by rfl)), retoss_eq _ ⟨hu.joined c a ha (block_iff.1 hB).1, hu.inv.fresh ha h0, hu.count ▸ hN⟩,
        redo_map]
      refine Tracks.draw _ fun z _ => ?_
      have e : retag (overwrite z) (u.1.2.after (mode Q n u.1) c (u.1.2.heard (mode Q n u.1) a none r off) (.inr ({ m with coin := some v }, k'))).2 =
          (u.1.2.after (mode Q n u.1) c (u.1.2.heard (mode Q n u.1) a none r off)
            (.inr ({ m with coin := some ((v.1.1, overwrite z v.1.2), v.2) }, k'))).2 := by
        have : a.party ∈ MoulinBlock.Engine.Echo.one.senders a.dg.1 := Finset.mem_union_left _ hB.old
        simp only [retag, World.after, World.heard, hm, Option.filter_some, this, decide_true, if_true, Option.toList_some,
          List.map_cons, List.map_nil, List.cons_append, List.modifyHead_cons, Option.map_some]
      simp only [Function.comp_apply]
      erw [e]
      have kept := hu.inv.opened (μ := mode Q n u.1) (off := off) (v := ((v.1.1, overwrite z v.1.2), v.2)) ha hB h0 hw hA hm hk'
      erw [signsOf_overwrite] at kept
      exact .pure ⟨kept, (List.length_append ..).trans (congrArg (· + 1) hu.count), tasks _⟩
theorem look_tracks (hu : Good Q n N u) : Tracks (drop2 Q) (fun l v => l = seen u ∧ v = u)
    (tossLaw Q n .look u) (simLaw Q n false .look (drop2 Q u)) := by
  show Tracks _ _ (simLaw Q n true .look u) _
  rw [simLaw_eq, simLaw_eq]
  erw [law_pure, law_pure, PMF.pure_map, PMF.pure_map]
  exact .pure (s := u) ⟨rfl, rfl⟩
theorem join_tracks (hu : Good Q n N u) (i c old) : Tracks (drop2 Q)
    (fun r v => Good Q n N v ∧ v.1 = u.1 ∧ ((∃ y ∈ r.join, .token () ∈ y.2) → c ∈ (prep v.2.1).joined))
    (tossLaw Q n (.base (.inl (.step i c (.inl (.other (.coin c old)))))) u)
    (simLaw Q n false (.base (.inl (.step i c (.inl (.other (.coin c old)))))) (drop2 Q u)) := by
  have mild : Mild Q (.base (.inl (.step i c (.inl (.other (.coin c old)))))) u :=
    ⟨fun _ e => by cases e; trivial, nofun, nofun, nofun⟩
  refine (mild_tracks hu mild).mono fun r hr h => ⟨h, ?_⟩
  change r ∈ (simLaw Q n true _ u).support at hr
  rw [simLaw_eq] at hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  erw [MoulinBlock.Engine.answer, if_pos rfl] at hy
  obtain ⟨z, hz, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hy
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
  exact ⟨rfl, leaves_of_path answer_join w hw⟩
theorem call_tracks {x : Play Q Z C R} (hu : Good Q n N u) (hx : Mild Q x u) :
    Tracks (drop2 Q) (fun r => Good Q n r.2) (lawWith (tossLaw Q n) ((·, N) <$> call x) u)
      (lawWith (simLaw Q n false) ((·, N) <$> call x) (drop2 Q u)) := by
  erw [lawWith_map, lawWith_map, lawWith_call, lawWith_call]
  exact (mild_tracks hu hx).map fun _ _ h => ⟨rfl, h⟩
abbrev Fits (q : Prog (Play Q Z C R) MoulinBlock.Engine.Move.Reply (β × ℕ)) (u : Sim Z C R × Low Q Z C R) : Prop :=
  Tracks (drop2 Q) (fun r => Good Q n r.2) (lawWith (tossLaw Q n) q u) (lawWith (simLaw Q n false) q (drop2 Q u))
theorem fits_ite {c : Prop} {_ : Decidable c} {a b : Prog (Play Q Z C R) MoulinBlock.Engine.Move.Reply (β × ℕ)}
    (ha : c → Fits (n := n) a u) (hb : ¬ c → Fits (n := n) b u) : Fits (n := n) (if c then a else b) u := by
  split_ifs with h
  exacts [ha h, hb h]
theorem fits_look (hu : Good Q n N u) {f : _ → Prog (Play Q Z C R) MoulinBlock.Engine.Move.Reply (β × ℕ)}
    (hf : Fits (n := n) (f (seen u)) u) : Fits (n := n) (call (.look : Play Q Z C R) >>= f) u :=
  (look_tracks hu).bind fun _ _ ⟨e, e'⟩ => e ▸ e' ▸ hf
theorem fits_pass {c : ℕ} {v : Entry} (hu : Good Q n N u)
    (h : ∀ a : MoulinBlock.Engine.Run _, u.1.2.runs[c]? = some a → Block.Joined.Toss.Batch a.dg.1 → v.sid = c) :
    Fits (n := n) (β := Option Unit) ((·, N) <$> call (.pass c v : Play Q Z C R)) u :=
  call_tracks hu ⟨nofun, nofun, nofun, fun _ _ a e => by cases e; exact h a⟩
theorem admit_tracks (x : Play Q Z C R) (hu : Good Q n N u) : Fits (n := n) (admit Q x N) u := by
  fun_cases admit Q x N
  · exact .pure hu
  · refine fits_look hu ((join_tracks hu _ _ _).bind fun r v ⟨hv, e, hj⟩ => fits_ite (fun h => ?_) fun _ => .pure hv)
    refine call_tracks hv ⟨nofun, nofun, fun _ _ _ _ => ?_, nofun⟩
    have := hj h
    rw [List.length_map] at this
    rwa [e]
  · refine fits_look hu (fits_ite (fun ⟨y, hy, ho⟩ => fits_ite (fun hN => ?_) fun _ => .pure hu) fun h => ?_)
    · obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 ((List.getElem?_map ..).symm.trans hy)
      unfold Fits
      erw [lawWith_map, lawWith_map, lawWith_call, lawWith_call]
      exact (opening_tracks hu ha (opens_iff.1 ho).1 (opens_iff.1 ho).2 hN).map fun _ _ h => ⟨rfl, h⟩
    · refine call_tracks hu ⟨nofun, fun _ _ _ _ a e ha hB h0 => ?_, nofun, nofun⟩
      obtain ⟨rfl, -⟩ := MoulinBlock.Engine.Move.reply.inj e
      exact h ⟨_, seen_at ha, opens_iff.2 ⟨hB, h0⟩⟩
  · refine fits_look hu (fits_pass hu fun a ha ⟨_, _, _, _, hb⟩ => ?_)
    rw [if_pos ⟨_, seen_at ha, by rw [hb]⟩]
  · rename_i h1 h2 h3 h4
    rw [show admit Q x N = (·, N) <$> call x by rw [admit] <;> assumption]
    refine call_tracks hu ⟨fun y e => ?_, fun c r held off _ e => (h3 c r held off e).elim, fun j t e hb => ?_,
      fun c v _ e => (h4 c v e).elim⟩
    · rcases y with _ | _ | _ | ⟨c, (_ | _ | _ | sid) | _⟩ <;> first | trivial | exact (h1 c sid e).elim
    · obtain ⟨k⟩ := t
      obtain ⟨_, _, _, _, rfl⟩ : ∃ P h o K, k = .batch P h o K := hb
      exact (h2 _ _ _ _ _ e).elim

/-- The value of a layer around the adversary under the rules. -/
theorem value_eq (L : Layer _ (MoulinBlock.Engine.Move.Reply (F := face Q Z C R)) (Forgery τ) _ (face Q Z C R).R (Forgery τ))
    (b : Bool) (A : Attacker Q Z C R) : ENNReal.ofReal ((drawn Q b Z C R).ideal.chance (L.run A)) =
      val (low Q b) (fun a t => lazy IdealSigner.Oracle.law ((drawn Q b Z C R).last a t.1) t.2 true)
        (L.run A ((), fun i => if i ∈ C then some .init else none))
        (((⟨⟨(), C.toList.map .corrupt⟩, fun _ => .init, (.empty, 0), .init _⟩, fun _ _ => False), []), fun _ => none) := by
  rw [valued]
  erw [raise_lower, avg_pure]
  congr 1
  · funext x t; exact congrArg (fun q => (lazyT _ q t.2).map _) (raise_lower _)
attribute [local irreducible] MoulinBlock.Engine.crs MoulinBlock.Engine.trapdoor admit low MoulinBlock.Engine.answer
theorem law_run (b : Bool) (host) (A : Attacker Q Z C R) (i) (t : Low Q Z C R) :
    lawWith (low Q b) (Layer.run { simulator (α := Forgery τ) (rules n) with host := host } (admitted A) i) t =
      (law (low Q b) MoulinBlock.Engine.crs t).bind fun s => (law (low Q b) MoulinBlock.Engine.trapdoor s.2).bind fun π =>
        (lawWith (under (under (side (low Q b)) host) (admit Q)) (A (i, s.1.withTrapdoor π.1))
          (0, ((s.1.withTrapdoor π.1, π.1), .empty), π.2)).map fun r => (r.1, r.2.2.2) := by
  refine (lawWith_aside (F := face Q Z C R) _ _ _ _).trans ((lawWith_seq _ _ _ _).trans ?_)
  refine (bind_left ((law_inIdeal (F := face Q Z C R) _ _ _).trans (law_bind _ _ _ _)) _).trans ((PMF.bind_bind ..).trans (congrArg _ (funext fun s => ?_)))
  refine (bind_left (law_bind _ _ _ _) _).trans ((PMF.bind_bind ..).trans (congrArg _ (funext fun π => ?_)))
  refine (PMF.pure_bind ..).trans ((lawWith_seq _ _ _ _).trans ?_)
  refine (bind_left (lawWith_serve _ _ _ _) _).trans ((PMF.bind_map ..).trans ?_)
  refine (bind_left ((lawWith_map _ _ _).trans (congrArg (PMF.map _) (lawWith_serve _ _ _ _))) _).trans ?_
  exact (PMF.bind_map ..).trans (PMF.bind_map ..)
theorem run_tracks (A : Attacker Q Z C R) (i) (t : Low Q Z C R) (ht : Kept Q [] ∅ t) : Tracks (drop Q) (fun _ _ => True)
    (lawWith (low Q true) ((tossing Q n).run (admitted A) i) t)
    (lawWith (low Q false) ((simulator (rules n)).run (admitted A) i) (drop Q t)) := by
  have draws {β : Type} {q : MoulinBlock.Engine.Mid (face Q Z C R) β} (hq : Asks (Calm []) q) {t} (ht : Kept Q [] ∅ t) :
      Tracks (drop Q) (fun _ => Kept Q [] ∅) (law (low Q true) q t) (law (low Q false) q (drop Q t)) :=
    law_abs (drop Q) (low_tracks Q) hq ht
  rw [show lawWith (low Q true) ((tossing Q n).run (admitted A) i) t = _ from law_run true (tossing Q n).host A i t,
    show lawWith (low Q false) ((simulator (rules n)).run (admitted A) i) (drop Q t) = _ from
      law_run false (simulator (rules n)).host A i (drop Q t)]
  refine (draws asks_crs ht).bind fun s t ht => (draws asks_trapdoor ht).bind fun π t ht => ?_
  exact (Tracks.lawWith (abs := fun v : ℕ × Sim Z C R × Low Q Z C R => (v.1, drop2 Q v.2)) (K := fun v => Good Q n v.1 v.2)
    (fun x v hv => (admit_tracks x hv).map fun _ _ h => ⟨rfl, h⟩) _
    (s := (0, ((s.withTrapdoor π, π), .empty), t)) ⟨ht.1 ▸ Inv.empty, congrArg _ ht.1, nofun⟩).map fun _ _ _ => ⟨rfl, trivial⟩
end Toss
open Block.Joined (rules admitted tossing)
open Block.Joined.Toss (Low Kept drop) in
open Common Common.Hop Toss in
theorem tosses : Tosses := fun Q Z C R n A => by
  refine (ENNReal.ofReal_le_ofReal_iff (by exact ENNReal.toReal_nonneg)).1 (le_of_eq ?_)
  refine (value_eq (MoulinBlock.Engine.simulator (rules n)) false (admitted A)).trans
    (Eq.trans (Eq.symm ?_) (value_eq (tossing Q n) true (admitted A)).symm)
  have key (i) (t : Low Q Z C R) (ht : Kept Q [] ∅ t) (f : Bool → Threshold.Forgery τ → Low Q Z C R → ENNReal)
      (hf : ∀ a t, f true a t = f false a (drop Q t)) : val (low Q true) (f true) ((tossing Q n).run (admitted A) i) t =
      val (low Q false) (f false) ((MoulinBlock.Engine.simulator (rules n)).run (admitted A) i) (drop Q t) := by
    rw [val, val, ← (run_tracks A i t ht).1, avg_map]
    exact congrArg _ (funext fun r => hf _ _)
  exact key _ _ ⟨rfl, Set.empty_subset _⟩ (fun b a t => lazy _ ((drawn Q b Z C R).last a t.1) t.2 true) fun _ _ => rfl
end Block.Late.Joined

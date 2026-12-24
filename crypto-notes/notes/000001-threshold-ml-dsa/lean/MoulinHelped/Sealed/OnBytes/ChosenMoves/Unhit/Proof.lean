import MoulinHelped.Sealed.OnBytes.ChosenMoves.Unhit.Lines
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Forks.Proof
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Tables.Counts
import MoulinHelped.Sealed.OnBytes.Unhit.Proof
/-! # A fork with no copy and no repeated draw is a collision, with key runs -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.NoHit
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Shared.Games Moulin.Proof
open MoulinHelped.Sealed.OnBytes.NoHit (aged dear toll pay_real mass64 on_splits)
open scoped ENNReal
variable {G : Setup} {α β : Type} {K : MoulinHelped.Kem}

abbrev St (K : MoulinHelped.Kem) (G : Setup) := (onBytes K G).State
/-- The step of machine i from the state s. -/
def stepping (i : Party G) (x : Command (types G Unit) ⊕ Bid) (s : St K G) : Octets G ((Said G × List (Note (types G Unit))) × St K G) := do
  let o ← x.elim (pure ∘ .inl) fun b => .inr <$> order s.1.2.pk K i s.2.2 b
  (fun y => ((y.1.1.1, []), ((s.1.1.1, y.1.1.2), y.1.2), y.2, s.2.2 ++ (y.1.1.1.stored.map (y.1.1.1.name, ·, y.1.1.1.about)).toList)) <$>
    runs K s.1.2.pk i s.1.1.1 (s.1.1.2.step i (wire K G) o) s.1.2 s.2.1
theorem answer_step (i run x) (c : Config (onBytes K G)) : (Model.static fun c => c.T - 1 : Model (onBytes K G)).answer (.step i run x) c =
    if ¬ c.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ c.log.Started i run t) then .draw (.pure ()) fun _ =>
      (fun y => (some y.1, stepped c i run x y.1 y.2 c.shared)) <$> stepping i x (c.state i) else pure (none, c) := by
  rw [Model.answer]
  by_cases u : ¬ c.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ c.log.Started i run t)
  swap; · rw [if_neg u, if_neg fun v => u ⟨v.1, v.2.2⟩]
  rw [if_pos u, if_pos ⟨u.1, trivial, u.2⟩]
  refine congrArg (Prog.draw (.pure ())) (funext fun _ => ?_)
  show (Prog.serve _ (onOracles _) _ >>= _) = _
  rw [serve_link, bind_map_left, bind_pure_comp]; rfl
theorem pk_stays (pk i ks) (q : Acts G β) (b l) : Leaves (fun r => r.1.2.pk = b.pk) (runs K pk i ks q b l) :=
  leaves_served (P := fun r : β × RealKem.Purse G => r.2.pk = b.pk) (Hop.leaves_serve _ (Inv := fun b' => b'.pk = b.pk) (fun z s u => by
    rcases z with z | _ | _
    exacts [fun _ => u, u, u]) _ b rfl) _ _
theorem logs_stepping (hG : G.Ok) (dense : Dense G) {i} (c : i ∉ G.corrupt) {s : St K G} {L ag dr mk n x} (run) (h : Lined K s.1.2.pk i s.1.1.1 L s.1.1.2 ag dr mk n)
    (nc : ∀ p p', x ≠ .inr (.copy p p')) (nd : (drawn x dr).Nodup) : Logs (stepping i x s) L fun y L' => L ⊆ L' ∧ y.2.1.1.1 = s.1.1.1 ∧ y.2.1.2.pk = s.1.2.pk ∧
      (Hop.Apart opening64 L' → Lined K s.1.2.pk i s.1.1.1 L' y.2.1.1.2 (aged y.1.1.mark ag) (drawn x dr) (marked y.1.1.mark mk)
        (n + (keyStart (K := K) (.step i run x) && greeted y.1.1).toNat)) := by
  have ks : Leaves (fun o : Command (types G Unit) ⊕ Order G => ∀ p t s parts about, o = .inr (.start p t s parts about) → (∀ S key K, t ≠ .batch S key K) → keyStart (K := K) (.step i run x))
      (x.elim (pure ∘ .inl) fun b => .inr <$> order s.1.2.pk K i s.2.2 b) := by
    rcases x with _ | b
    · exact nofun
    · exact Hop.leaves_bind (order_starts (K := K) (pk := s.1.2.pk) s.2.2 i run b) fun o u p t s parts about e v => u (by cases e; cases t <;> first | rfl | exact (v _ _ _ rfl).elim)
  refine ((logs_order _ x L).both ks).bind fun o L₁ ⟨u₁, hk⟩ => ?_
  refine ((acted_step hG dense c (h.mono u₁.1 (List.Subset.refl _) rfl) u₁.2 hk nc nd s.1.2 s.2.1).both (pk_stays s.1.2.pk i s.1.1.1 _ s.1.2 s.2.1)).bind fun y L₂ u₂ => ?_
  exact ⟨List.Subset.trans u₁.1 u₂.1.1, rfl, u₂.2, u₂.1.2⟩
theorem ages_cons {W : Wire G} (pub i run x) (y : Said G) (n l) (rid) : ages (W := W) ⟨pub, .step i run x y n :: l⟩ i rid = aged y.mark (ages (W := W) ⟨pub, l⟩ i) rid := by
  obtain ⟨_, _, _ | ⟨t, r, n⟩, _, _, _, _⟩ := y
  · rfl
  · by_cases v : r = rid <;> simp [ages, aged, v]
theorem log_stepped (c : Config (onBytes K G)) (i run x y s) : ∃ x', (RealKem.plain (asRead (stepped c i run x y s c.shared))).log =
    ⟨(RealKem.plain (asRead c)).log.pub, .step i run x' y.1 y.2 :: (RealKem.plain (asRead c)).log.events⟩ := ⟨_, rfl⟩
theorem ages_other {W : Wire G} (pub) {i j} (e : j ≠ i) (run x) (y : Said G) (n l) : ages (W := W) ⟨pub, .step i run x y n :: l⟩ j = ages (W := W) ⟨pub, l⟩ j := by
  funext rid
  obtain ⟨_, _, _ | ⟨t, r, n⟩, _, _, _, _⟩ := y
  · rfl
  · exact List.filterMap_cons_none (if_neg fun v => e v.1.symm)
/-- The sessions in which machine i has stepped, and the starts of key runs that it took. -/
def sessions {W : Wire G} (w : Log (layered W)) (i : Party G) (t : Task G) (rid : Dig) : Prop := ∃ run x y n notes, .step i run x y notes ∈ w.events ∧ y.mark = some (t, rid, n)
def asked (w : Log (onBytes K G)) (i : Party G) : ℕ := w.events.countP fun | .step j run x y _ => decide (j = i) && (keyStart (K := K) (.step j run x) && greeted y) | _ => false
theorem sessions_cons {W : Wire G} (pub i run x) (y : Said G) (n l) (j t rid) (h : sessions (W := W) ⟨pub, .step i run x y n :: l⟩ j t rid) :
    sessions (W := W) ⟨pub, l⟩ j t rid ∨ j = i ∧ ∃ k, y.mark = some (t, rid, k) :=
  let ⟨a, b, c, d, e, m, v⟩ := h; (List.mem_cons.1 m).elim (fun q => by cases q; exact .inr ⟨rfl, d, v⟩) fun m => .inl ⟨a, b, c, d, e, m, v⟩
theorem asked_sum (w : Log (onBytes K G)) : ∑ i, asked w i = w.events.countP fun | .step i run x y _ => keyStart (K := K) (.step i run x) && greeted y | _ => false := by
  obtain ⟨pub, l⟩ := w
  induction l with
  | nil => simp [asked]
  | cons e l ih =>
    simp only [asked, List.countP_cons, sum_add_distrib] at ih ⊢
    rw [ih]
    cases e with
    | corrupt => simp
    | step j run x y n => cases k : keyStart (K := K) (.step j run x) && greeted y <;> simp [k]
def AllLined (c : Config (onBytes K G)) (L : Notes G) : Prop := (∀ i ∈ G.corrupt, c.log.Corrupt i ∧ ∀ t rid, ¬ sessions (RealKem.plain (asRead c)).log i t rid) ∧
  (Unhit c.log → Hop.Apart opening64 L → ∀ i ∉ G.corrupt, Lined K (c.state i).1.2.pk i (c.state i).1.1.1 L (c.state i).1.1.2 (ages (RealKem.plain (asRead c)).log i) (seedsAsked c.log i)
    (sessions (RealKem.plain (asRead c)).log i) (asked c.log i))
theorem lined_answer (hG : G.Ok) (dense : Dense G) (x) (nx : ¬ Threshold.Move.isOracle x) {c : Config (onBytes K G)} {L} (h : AllLined c L) :
    Logs ((Model.static fun c => c.T - 1 : Model (onBytes K G)).answer x c) L fun y L' => AllLined y.2 L' := by
  cases x with
  | oracle z => exact (nx rfl).elim
  | corrupt i => rw [Model.answer, if_neg fun u => u.1]; exact h
  | ideal _ x => rw [Model.answer]; split_ifs; exacts [h, h]
  | step i run x =>
    rw [answer_step]; split_ifs with may
    swap; · exact h
    intro _
    have ci : i ∉ G.corrupt := fun m => may.1 (h.1 i m).1
    have bad {y s'} (j) (m : j ∈ G.corrupt) : (stepped c i run x y s' c.shared).log.Corrupt j ∧ ∀ t rid, ¬ sessions (RealKem.plain (asRead (stepped c i run x y s' c.shared))).log j t rid := by
      obtain ⟨_, q⟩ := log_stepped c i run x y s'
      rw [q]
      exact ⟨List.mem_cons_of_mem _ (h.1 j m).1, fun t rid u => (sessions_cons _ _ _ _ _ _ _ _ _ _ u).elim ((h.1 j m).2 t rid) fun v => ci (v.1 ▸ m)⟩
    have older {y s'} (u : Unhit (stepped c i run x y s' c.shared).log) : Unhit c.log ∧ (∀ p p', x ≠ .inr (.copy p p')) ∧ (drawn x (seedsAsked c.log i)).Nodup ∧
        (seedsAsked (stepped c i run x y s' c.shared).log i = drawn x (seedsAsked c.log i)) ∧ ∀ j ≠ i, seedsAsked (stepped c i run x y s' c.shared).log j = seedsAsked c.log j := by
      have own : seedsAsked (stepped c i run x y s' c.shared).log i = drawn x (seedsAsked c.log i) := by
        rcases x with _ | _ | _ | _ | _ <;> simp [seedsAsked, stepped, Log.add, drawn]
      have other : ∀ j ≠ i, seedsAsked (stepped c i run x y s' c.shared).log j = seedsAsked c.log j := fun j e => by
        rcases x with _ | _ | _ | _ | _ <;> simp [seedsAsked, stepped, Log.add, e.symm]
      refine ⟨⟨fun _ _ _ _ _ _ m => u.1 _ _ _ _ _ _ (List.mem_cons_of_mem _ m), fun j => ?_⟩, fun p p' e => by subst e; exact u.1 i run p p' y.1 y.2 (List.mem_cons_self ..),
        own ▸ u.2 i, own, other⟩
      by_cases e : j = i
      · have := own ▸ u.2 i
        subst e; unfold drawn at this; split at this
        exacts [(List.nodup_cons.1 this).2, this]
      · exact other j e ▸ u.2 j
    have sub {L' : Notes G} (s : L ⊆ L') (A : Hop.Apart opening64 L') : Hop.Apart opening64 L := fun a m b m' => A a (s m) b (s m')
    have others {y s' L'} (s : L ⊆ L') (u : Unhit (stepped c i run x y s' c.shared).log) (A : Hop.Apart opening64 L') (j) (cj : j ∉ G.corrupt) (e : j ≠ i) :
        let c' := stepped c i run x y s' c.shared
        Lined K (c'.state j).1.2.pk j (c'.state j).1.1.1 L' (c'.state j).1.1.2 (ages (RealKem.plain (asRead c')).log j) (seedsAsked c'.log j)
          (sessions (RealKem.plain (asRead c')).log j) (asked c'.log j) := by
      have ag : ages (RealKem.plain (asRead (stepped c i run x y s' c.shared))).log j = ages (RealKem.plain (asRead c)).log j := by
        obtain ⟨_, q⟩ := log_stepped c i run x y s'
        rw [q]; exact ages_other _ e ..
      have st : (stepped c i run x y s' c.shared).state j = c.state j := @update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ e _ c.state
      dsimp only
      rw [(older u).2.2.2.2 j e, ag, st]
      refine (h.2 (older u).1 (sub s A) j cj).mono s (List.Subset.refl _) rfl (fun t rid v => ?_) (List.Sublist.countP_le (List.sublist_cons_self ..))
      obtain ⟨_, q⟩ := log_stepped c i run x y s'
      rw [q] at v
      exact (sessions_cons _ _ _ _ _ _ _ _ _ _ v).resolve_right fun w => e w.1
    by_cases good : Unhit c.log ∧ Hop.Apart opening64 L ∧ (∀ p p', x ≠ .inr (.copy p p')) ∧ (drawn x (seedsAsked c.log i)).Nodup
    swap
    · exact (Logs.grow (Hop.leaves_true _) (List.Subset.refl L)).bind fun y L₂ u₂ => ⟨bad, fun u A =>
        (good ⟨(older u).1, sub u₂.1 A, (older u).2.1, (older u).2.2.1⟩).elim⟩
    refine (logs_stepping hG dense ci run (h.2 good.1 good.2.1 i ci) good.2.2.1 good.2.2.2).bind fun y L₂ u₂ => ⟨bad, fun u A j cj => ?_⟩
    by_cases e : j = i
    swap; · exact others u₂.1 u A j cj e
    subst e
    have ag : ages (RealKem.plain (asRead (stepped c j run x y.1 y.2 c.shared))).log j = aged y.1.1.mark (ages (RealKem.plain (asRead c)).log j) := by
      obtain ⟨_, q⟩ := log_stepped c j run x y.1 y.2
      rw [q]; exact funext (ages_cons _ _ _ _ _ _ _)
    have st : (stepped c j run x y.1 y.2 c.shared).state j = y.2 := by simp only [stepped, update_self]
    dsimp only
    rw [(older u).2.2.2.1, ag, st, u₂.2.1, u₂.2.2.1]
    refine (u₂.2.2.2 A).mono (List.Subset.refl _) (List.Subset.refl _) rfl (fun t rid v => ?_) (le_of_eq ?_)
    · obtain ⟨_, q⟩ := log_stepped c j run x y.1 y.2
      rw [q] at v
      exact (sessions_cons _ _ _ _ _ _ _ _ _ _ v).imp_right And.right
    · show _ = List.countP _ (_ :: _)
      rw [List.countP_cons]; dsimp only
      by_cases k : (keyStart (K := K) (.step j run x) && greeted y.1.1) = true <;> simp only [asked, k, decide_true, Bool.true_and, Bool.false_eq_true, if_true, if_false] <;> rfl

/-! ## Counts -/
abbrev heed (z : Octet G) : ℕ := (heeded z).toNat
theorem pay_call (z : Octet G) : Pay heed (.ask z .ret : Octets G _) 1 fun _ => True := .ask z id (Bool.toNat_le _) fun _ => trivial
theorem pay_elim {δ : Type} (o : Option Fun) {p : Octets G δ} (hp : Pay heed p 1 fun _ => True) (g : (f : Fun) → f.Ans → δ) : Pay heed (o.elim p fun f => g f <$> fn f) 77 fun _ => True := by
  cases o
  exacts [hp.up (by omega), .map _ ((pay_call _).up (by omega))]
theorem pay_value (pk) (x : Spot G) : Pay heed (value pk x) 77 fun _ => True := by
  have one (f h) : Pay heed (drawnAt (G := G) f h) 1 fun _ => True := by
    cases f
    exacts [.ret trivial, .map _ (pay_call _)]
  cases x with
  | streams rk n =>
    have len : uses.length ≤ 38 := by rw [uses, length_toList, card_univ]; decide
    exact ⟨Nat.zero_le _, fun _ => Pay.up (n := 38 * (1 + (1 + 0)) + 0) (Pay.bind (.mapM' _ len fun u _ =>
      Pay.bind (P := fun _ => True) (.map _ (one ..)) fun _ _ => (one ..).bind fun _ _ => .ret trivial) fun _ _ => .ret trivial) (by decide : _ ≤ 77 - 0)⟩
  | keyed k u =>
    cases u with
    | pad v p => exact ⟨Nat.zero_le _, fun _ => Pay.up (n := 1 + (1 + 0)) ((one ..).bind fun _ _ => (one ..).bind fun _ _ => .ret trivial) (by decide : _ ≤ 77 - 0)⟩
    | _ => refine pay_elim _ ?_ _; exact ⟨Bool.toNat_le _, fun _ => trivial⟩
  | dither =>
    rw [value]; split
    exacts [Pay.up (n := 8 * 1) (Pay.each fun _ => pay_call _) (by omega), (pay_call _).up (by omega)]
  | _ => refine pay_elim _ ?_ _; exact ⟨Bool.toNat_le _, fun _ => trivial⟩
theorem pay_more (pk top) (x : More G) : Pay heed (valueMore pk top x) 77 fun _ => True := by
  cases x with
  | wide => exact Pay.up (n := 4 * 1) (Pay.each fun _ => pay_call _) (by omega)
  | source => exact ⟨(Bool.toNat_le _).trans (by omega), fun _ => trivial⟩
  | _ => refine pay_elim _ ?_ _; exact ⟨Bool.toNat_le _, fun _ => trivial⟩
def rich : Oracle G → ℕ | .inl (.inl _) => 0 | _ => 77
theorem pay_serve (pk) (z : Oracle G) (l) : Pay heed (serve pk z l) (rich z) fun _ => True := by
  rcases z with (z | x) | x
  · exact .map _ (.ask (Sum.inl z) id le_rfl fun _ => trivial)
  · exact .map _ (pay_value pk x)
  · cases x with
    | context | cohort => rw [serve]; split; exacts [.map _ ((pay_call _).up (by simp [rich])), .map _ (pay_more ..)]
    | half k a b h => exact .map _ (pay_more pk l.read (.half k a b h))
    | coins v t i j => exact .map _ (pay_more pk l.read (.coins v t i j))
    | source y => exact .map _ (pay_more pk l.read (.source y))
    | wide y => exact .map _ (pay_more pk l.read (.wide y))
def fee : Wish G → ℕ
  | .old .. => 0 | .cts _ | .context .. | .cohort .. => 77 | .send .. => 231 | .flow .. | .wide .. => 385
def charge (i : Party G) : Wish G → ℕ | .old _ x => (peers i x).length * 154 + toll x | x => fee x
theorem pay_wishes (i spare hedge) (x : Wish G) : Pay (Sum.elim rich fun _ => 0) (x.real i spare hedge) (charge i x) fun _ => True := by
  have pt (x : Spot G) : Pay (Sum.elim rich fun _ => 0) (point x) 77 fun _ => True := .ask (Sum.inl (Sum.inl (Sum.inr x))) id le_rfl fun _ => trivial
  have mr (x : More G) : Pay (Sum.elim rich fun _ => 0) (more x) 77 fun _ => True := .ask (Sum.inl (Sum.inr x)) id le_rfl fun _ => trivial
  have km (x : Kem G) : Pay (Sum.elim rich fun _ => 0) (kem x) 0 fun _ => True := .ask (Sum.inr x) id le_rfl fun _ => trivial
  have key (j h) : Pay (Sum.elim rich fun _ => 0) (keyOf i spare j h) 154 fun _ => True := by
    cases h
    · exact .ret trivial
    rw [keyOf]; split
    · exact Pay.up (n := 77 + (0 + (77 + 0))) ((mr _).bind fun _ _ => (km _).bind fun _ _ => (mr _).bind fun _ _ => .ret trivial) le_rfl
    · exact Pay.up (n := 0 + (77 + (0 + (77 + 0)))) ((km _).bind fun _ _ => (mr _).bind fun _ _ => (km _).bind fun _ _ => (mr _).bind fun _ _ => .ret trivial) le_rfl
  have sec (s) : Pay (Sum.elim rich fun _ => 0) (secretOf i hedge s) (77 + 77) fun _ => True := Pay.bind (pt _) fun _ _ => pt _
  cases x with
  | old κ x =>
    refine Pay.bind (P := fun _ => True) ((Pay.mapM _ fun j _ => Pay.map _ (key j _)).mono le_rfl fun _ _ => trivial) fun _ _ => (pay_real i _ _ x).via fun z => ?_
    cases z with
    | inl z => exact .ask (Sum.inl (Sum.inl (Sum.inl z))) id le_rfl fun _ => trivial
    | inr y => exact .map _ (pt _)
  | cts => exact pt _
  | send =>
    refine Pay.up (n := 77 + 77 + (77 + 0)) (Pay.bind (sec _) fun _ _ => Pay.bind (mr _) fun _ _ => ?_) le_rfl
    split; exacts [.ret trivial, km _]
  | flow => exact Pay.up (n := 154 + (77 + (77 + (77 + 0)))) (Pay.bind (key ..) fun _ _ => Pay.bind (pt _) fun _ _ => Pay.bind (pt _) fun _ _ => Pay.bind (pt _) fun _ _ => .ret trivial) le_rfl
  | wide => exact Pay.up (n := 77 + 77 + (77 + (77 + 77))) (Pay.bind (sec _) fun _ _ => Pay.bind (pt _) fun _ _ => Pay.bind (mr _) fun _ _ => .map _ (mr _)) le_rfl
  | context | cohort => exact mr _
def AllFit (c : Config (onBytes K G)) : Prop := ∀ i, (c.state i).1.1.2.Fit (fun _ _ => True) i
theorem pay_answer (hG : G.Ok) (x) (nx : ¬ Threshold.Move.isOracle x) {c : Config (onBytes K G)} (h : AllFit c) :
    Pay heed ((Model.static fun c => c.T - 1 : Model (onBytes K G)).answer x c) (2 ^ 11 * G.n + 2 ^ 19) fun y => AllFit y.2 := by
  cases x with
  | oracle z => exact (nx rfl).elim
  | corrupt i => rw [Model.answer, if_neg fun u => u.1]; exact .ret h
  | ideal _ x => rw [Model.answer]; split_ifs; exacts [h, h]
  | step i run x =>
    rw [answer_step]; split_ifs
    swap; · exact .ret h
    intro _ _
    have prices : Prices (G := G) i (charge i) (fun _ _ => True) 0 77 77 385 231 231 231 98637 59136 231 77 231 385 29568 29568 := by
      refine ⟨fun _ => trivial, fun κ _ => ?_, fun _ _ _ _ S _ _ u _ => ?_, fun _ _ _ S _ u => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · constructor <;> intros <;> simp only [charge, peers, toll, List.length_nil, List.length_singleton] <;> first | omega | (have := others_card ‹Finset (Party G)› i; omega)
      · have := others_card S i; simp only [charge, peers, toll]; omega
      · have := others_card S i; simp only [charge, peers, toll]; omega
      all_goals intros; exact le_rfl
    refine Pay.map _ (Pay.up (n := 5 * 1 + (price G 0 77 77 385 231 231 231 98637 59136 231 77 231 385 29568 29568 + 77)) (Pay.bind (P := fun _ => True) ?_ fun o _ => ?_)
      (by unfold price rate; omega))
    · rcases x with _ | b
      exacts [.ret trivial, .map _ (.ofCalls (order_calls _ _ b) fun _ => Bool.toNat_le _)]
    refine Pay.map _ (((((pay_desk_fit (W := wire K G) prices hG (h i) o).via (pay_wishes i _ _)).serve (w' := rich) (fun z b => ?_) _).serve (pay_serve _) _).mono le_rfl fun y u j => ?_)
    · rcases z with z | _ | _
      exacts [.ask z _ le_rfl fun _ => trivial, .ret trivial, .ret trivial]
    by_cases e : j = i
    · subst e; simp only [stepped, update_self]; exact u (.inr fun _ _ => trivial)
    · have st {y s'} : (stepped c i run x y s' c.shared).state j = c.state j := @update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ e _ c.state
      dsimp only; rw [st]; exact h j
theorem thin (z : Octet G) (w : heeded z) (d : Dig) : (Octet.law G z).toOuterMeasure {y | opening64 z y = d} ≤ .ofReal (1 / 2 ^ 512) := by
  rcases z with z | f | x | x
  · cases w
  · exact OnBytes.NoHit.thin (G := G) (.inr (.inl f)) rfl d
  · cases x with
    | hash | draw | nonce => exact mass64 d
    | _ => cases w
  · cases w
/-- Some honest party has taken two steps with one identifier and one number, or few starts have passed a cap. -/
def Parts (c : Config (onBytes K G)) : Prop := Unhit c.log ∧ ¬ (Forked (RealKem.plain (asRead c)).log (fun _ => 0) (fun _ => 0) ∧ (Few c.log → Caps (RealKem.plain (asRead c)).log))
theorem few_sessions {c : Config (onBytes K G)} {L} (h : AllLined c L) (u : Unhit c.log) (A : Hop.Apart opening64 L) (P : Task G → Prop) (hP : ∀ S key K, ¬ P (.batch S key K)) :
    {rid | ∃ t, P t ∧ Ran (RealKem.plain (asRead c)).log t rid}.ncard ≤ ∑ i, asked c.log i := by
  have (i : Party G) : ∃ l : List ℕ, l.length ≤ asked c.log i ∧ ∀ t rid, P t → sessions (RealKem.plain (asRead c)).log i t rid →
      rid ∈ l.toFinset.image fun p => (((c.state i).1.1.2.procs p).map (·.proc.rid)).getD 0 := by
    by_cases ci : i ∈ G.corrupt
    · exact ⟨[], Nat.zero_le _, fun t rid _ v => ((h.1 i ci).2 t rid v).elim⟩
    obtain ⟨l, a, b⟩ := (h.2 u A i ci).keyed
    refine ⟨l, a, fun t rid p v => ?_⟩
    obtain ⟨q, s, m, -, e₁, e₂⟩ := (h.2 u A i ci).ran t rid v
    exact mem_image.2 ⟨q, List.mem_toFinset.2 (b q s m fun S key K e => hP S key K (e ▸ e₁ ▸ p)), by rw [show _ = some s from m]; exact e₂⟩
  choose l a b using this
  refine (Set.ncard_le_ncard (t := ↑(univ.biUnion fun i => (l i).toFinset.image fun p => (((c.state i).1.1.2.procs p).map (·.proc.rid)).getD 0))
    (fun rid m => by obtain ⟨t, p, i, v⟩ := m; exact mem_coe.2 (mem_biUnion.2 ⟨i, mem_univ _, b i t rid p v⟩)) (finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  exact card_biUnion_le.trans (sum_le_sum fun i _ => card_image_le.trans ((List.toFinset_card_le _).trans (a i)))
theorem parts_le (hG : G.Ok) (dense : Dense G) {A : Threshold.Adversary (onBytes K G) α} {v : Gains} {M} (hv : v.Bounds Threshold.Move.isOracle A)
    (hM : Common.Sends Threshold.Move.isOracle A M) :
    (Game.on (Octet.law G) (begun (onBytes K G) G.corrupt <$> (onBytes K G).setup) (Model.static fun c => c.T - 1 : Model (onBytes K G)).answer
      fun _ g => pure (decide (Parts g))).chance A ≤ v.collide 1 (hashed G M) (1 / 2 ^ 512) := by
  have free : Pay heed (begun (onBytes K G) G.corrupt <$> (onBytes K G).setup) 0 fun y => (∀ i, (y.2.state i).1.1.2 = {}) ∧ y.2.log.events = G.corrupt.toList.map Event.corrupt :=
    fun _ _ _ _ _ _ => ⟨fun _ => rfl, rfl⟩
  have first : Leaves (fun y : _ × Config (onBytes K G) => (∀ i, (y.2.state i).1.1.2 = {}) ∧ y.2.log.events = G.corrupt.toList.map Event.corrupt)
      (begun (onBytes K G) G.corrupt <$> (onBytes K G).setup) := fun _ _ _ => ⟨fun _ => rfl, rfl⟩
  have lowered {γ} {p : Octets G γ} {n P} (h : Pay heed p n P) : Pay (fun z => (onSide (Q' := Empty) heeded z).toNat) (lower p) n P :=
    h.via fun z => .ask (Sum.inr z) id le_rfl fun _ => trivial
  refine collide_le (Octet.law G) _ _ A heeded Threshold.Move.isOracle _ opening64 AllLined ?_ (fun x s L o u => ?_)
    (fun x s L o u => (lined_answer hG dense x o u).leaves) (fun a s L u => ?_) v 1 _ _ (by positivity) (fun x s o => ?_) hv (fun z z' y w _ _ => thin z w _) fun _ => ?_
  · refine Logs.leaves (P := fun y L => AllLined y.2 L) ((Logs.grow first (List.Subset.refl [])).mono fun y L u => ?_)
    have idle (i t rid) : ¬ sessions (RealKem.plain (asRead y.2)).log i t rid := fun ⟨_, _, _, _, _, m, _⟩ => by simp [RealKem.plain, asRead, u.2.2] at m
    refine ⟨fun i m => ⟨by rw [Log.Corrupt, u.2.2]; exact List.mem_map.2 ⟨i, mem_toList.2 m, rfl⟩, idle i⟩, fun _ _ i _ => ?_⟩
    have no (rid) : ages (RealKem.plain (asRead y.2)).log i rid = [] := by
      simp only [ages, RealKem.plain, asRead, u.2.2, List.map_map, List.filterMap_map]
      exact List.filterMap_eq_nil_iff.2 fun _ _ => rfl
    rw [u.2.1]
    exact ⟨nofun, nofun, fun rid n m => (by rw [no] at m; cases m), fun rid => no rid ▸ .nil, fun t rid m => (idle i t rid m).elim, [], Nat.zero_le _, nofun⟩
  · cases x with
    | oracle z => exact fun _ => u
    | _ => cases o
  · intro e A
    have e := of_decide_eq_true e
    have z (S : Finset (Party G)) (rid) : #{j ∈ S \ G.corrupt | ¬ (ages (RealKem.plain (asRead s)).log j rid).Nodup} ≤ 0 := by
      rw [filter_false_of_mem fun j m => not_not.2 ((u.2 e.1 A j (mem_sdiff.1 m).2).line rid)]; rfl
    refine e.2 ⟨fun t rid _ => ?_, fun few => ⟨?_, ?_⟩⟩
    · cases t
      exacts [z .., z .., .inl (z ..)]
    · refine le_trans (le_of_eq (congrArg _ (Set.ext fun rid => ?_))) ((few_sessions u e.1 A (fun t => ∃ ρ, t = .keygen ρ) nofun).trans ((asked_sum _).trans_le few.1))
      exact ⟨fun ⟨ρ, v⟩ => ⟨_, ⟨ρ, rfl⟩, v⟩, fun ⟨_, ⟨ρ, e⟩, v⟩ => by subst e; exact ⟨ρ, v⟩⟩
    · refine le_trans (le_of_eq (congrArg _ (Set.ext fun rid => ?_))) ((few_sessions u e.1 A (fun t => ∃ S key ρ, t = .reshare S key ρ) nofun).trans ((asked_sum _).trans_le few.2))
      exact ⟨fun ⟨S, key, ρ, v⟩ => ⟨_, ⟨S, key, ρ, rfl⟩, v⟩, fun ⟨_, ⟨S, key, ρ, e⟩, v⟩ => by subst e; exact ⟨S, key, ρ, v⟩⟩
  · cases x with
    | oracle z => exact ⟨.ask (.inr z) .ret, rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
    | _ => cases o
  · refine (lowered free).spends (Nat.zero_le _) fun y n hy l => ?_
    have (p : Prog _ _ α) : ∀ g n m, AllFit g → Law.Calls (!·.isOracle) p m → (2 ^ 11 * G.n + 2 ^ 19) * m ≤ n →
        Layer.Mine (Game.on (Octet.law G) (begun (onBytes K G) G.corrupt <$> (onBytes K G).setup) (Model.static fun c => c.T - 1 : Model (onBytes K G)).answer
          fun (_ : α) g => pure (decide (Parts g))) Threshold.Move.isOracle (onSide heeded) p g n := by
      induction p with
      | ret a => exact fun _ _ _ _ _ _ => trivial
      | draw q f ih => exact fun g n m u c l x hx => ih x g n m u (c x hx) l
      | ask x f ih =>
        intro g n m u c l
        show ite _ _ _
        split
        · rename_i o
          exact fun r => ih r g n m u (by simpa [o] using c.2 r) l
        · rename_i o
          have c₁ := c.1; simp only [o, Bool.not_false, Bool.toNat_true] at c₁
          obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
          rw [Nat.mul_succ] at l
          exact (lowered (pay_answer hG x o u)).spends (Nat.le_of_add_left_le l) fun r n' w l' =>
            ih r.1 r.2 n' m w (by simpa [o] using c.2 r.1) ((Nat.le_sub_of_add_le l).trans l')
    exact this _ _ _ M (fun i => by rw [hy.1]; exact ⟨nofun, nofun⟩) (hM _) l
theorem unhit_le (hG : G.Ok) (dense : Dense G) (win : Goal (layered (wire K G)) α) (R : Log (onBytes K G) → Prop) (Q : Log (layered (wire K G)) → Prop)
    (h : ∀ g : Config (onBytes K G), R g.log → ¬ Parts g → Q (RealKem.plain (asRead g)).log) {A} {v : Gains} {M} (hv : v.Bounds Threshold.Move.isOracle A)
    (hM : Common.Sends Threshold.Move.isOracle A M) : reachIn K R win A ≤ reach K (fun a g => do pure ((← win a g) ∧ Q g.log)) A + v.collide 1 (hashed G M) (1 / 2 ^ 512) := by
  have := countable_octet (G := G)
  refine le_trans ?_ (add_le_add le_rfl (parts_le hG dense hv hM))
  let l (a : α) (g : Config (onBytes K G)) : Octets G (Prop × Config (onBytes K G)) := (·, g) <$> (win a (RealKem.plain (asRead g))).via (oracle (fun _ => []) fun _ => [])
  let is (p : Prop) : Bool := @decide p (propDecidable p)
  have e (w : Goal (onBytes K G) α) (E : Prop × Config (onBytes K G) → Prop) (h : ∀ a g, w a g = E <$> l a g) :
      (Model.static fun c => c.T - 1 : Model (onBytes K G)).adv (.random (Octet.law G)) G.corrupt w A =
      (Game.on (Octet.law G) (begun (onBytes K G) G.corrupt <$> (onBytes K G).setup) (Model.static fun c => c.T - 1 : Model (onBytes K G)).answer
        fun a g => (fun r => is (E r)) <$> l a g).chance A := by
    rw [Model.adv, Env.Pr, Env.law_random, game_play, chance_on, ← lazy_decide]
    simp only [Hop.play, _root_.map_bind, h, Functor.map_map]; rfl
  rw [reachIn, reach, e _ (fun r => (r.1 ∨ RealKem.Twice K (wire K G) (asRead r.2) ∨ Split r.2) ∧ R r.2.log) fun _ _ => (Functor.map_map ..).symm,
    e _ (fun r => r.1 ∧ Q (RealKem.plain (asRead r.2)).log ∨ RealKem.Twice K (wire K G) (asRead r.2) ∨ Split r.2) fun _ _ => by
      simp only [l, bind_pure_comp, Hop.via_map, Functor.map_map]]
  refine (on_splits _ _ _ l A _ _ (fun r => is (Parts r.2)) fun r e => ?_).trans (add_le_add le_rfl
    (on_le _ (fun _ c c' => c = c') (fun g F F' h => avg_le_avg fun y _ => h _ _ _ rfl) (fun g x c c' F F' u h => ?_) (fun g a c c' u => ?_) A))
  · simp only [is, decide_eq_true_eq] at e ⊢
    exact (Classical.em (Parts r.2)).elim .inr fun u => .inl (e.1.imp_left fun b => ⟨b, h _ e.2 u⟩)
  · subst u; exact avg_le_avg fun y _ => h _ _ _ rfl
  · subst u
    rw [Functor.map_map, fixed_map, fixed_pure]
    exact le_of_eq (congrArg (fun p : PMF Bool => p true) (PMF.map_const _ (is (Parts c))))
theorem unhit_borne : UnhitBorne := fun G K v M hG dense => by
  have few : Bears G (fun _ => 0) fun _ => 0 := fun ρ h => by
    obtain ⟨a, b, -⟩ := (hG.2 ρ).2.2.resolve_left h.ne_empty
    exact ⟨a.2, by have : 2 * G.f ρ + 1 ≤ _ := (le_max_right ..).trans b; dsimp only; omega⟩
  have one (g : Config (onBytes K G)) (u : Unhit g.log) (p : ¬ Parts g) : Forked (RealKem.plain (asRead g)).log (fun _ => 0) fun _ => 0 := (not_not.1 fun w => p ⟨u, w⟩).1
  have two (g : Config (onBytes K G)) (u : Unhit g.log ∧ Few g.log) (p : ¬ Parts g) : Forked (RealKem.plain (asRead g)).log (fun _ => 0) (fun _ => 0) ∧ Caps (RealKem.plain (asRead g)).log :=
    (not_not.1 fun w => p ⟨u.1, w⟩).imp_right (· u.2)
  refine ⟨fun A hv hM => ⟨(unhit_le hG dense _ _ (Forked · (fun _ => 0) fun _ => 0) one hv hM).trans (add_le_add ?_ le_rfl),
      (unhit_le hG dense _ _ (fun w => Forked w (fun _ => 0) (fun _ => 0) ∧ Caps w) two hv hM).trans (add_le_add ?_ le_rfl)⟩,
    fun A hv hM => ⟨(unhit_le hG dense _ _ (Forked · (fun _ => 0) fun _ => 0) one hv hM).trans (add_le_add ?_ le_rfl),
      (unhit_le hG dense _ _ (fun w => Forked w (fun _ => 0) (fun _ => 0) ∧ Caps w) two hv hM).trans (add_le_add ?_ le_rfl)⟩⟩
  all_goals simp only [forgedAll, forgedTrusted, exposedAll, exposedTrusted, LawfulMonad.bind_assoc, pure_bind]
  · exact reach_mono hG (fun (f : Claim) g => (layered (wire K G)).verify g.log.pub (f.1.rho, high f.1.t) f.2.1 f.2.2)
      (fun _ _ _ s v => ⟨v.1.1, v.1.2.1, v.1.2.2.1, budget_of hG few s v.2, v.1.2.2.2⟩) A
  · exact reach_mono hG (fun (f : Claim) g => (layered (wire K G)).verify g.log.pub (f.1.rho, high f.1.t) f.2.1 f.2.2)
      (fun _ _ _ s v => ⟨v.1.1, v.1.2.1, v.1.2.2.1, budget_of hG few s v.2.1, v.2.2, v.1.2.2.2⟩) A
  · exact reach_mono hG found (fun _ _ _ s v => ⟨v.1.1, budget_of hG few s v.2, v.1.2⟩) A
  · exact reach_mono hG found (fun _ _ _ s v => ⟨v.1.1, budget_of hG few s v.2.1, v.2.2, v.1.2⟩) A
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.NoHit

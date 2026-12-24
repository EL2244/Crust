import MoulinMajority.Sealed.Keys.Proof.CoreFirstA
noncomputable section
namespace MoulinMajority.Sealed.Keys.Core.First
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Fix ora val up Rel Party Live Phased Phases Logged Signed' Good Base Seats world opening Did Ideal Sim Now start moving judged closing left moves
  Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Sealed.Core (answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf Late lastOf)
variable {G : Setup} {α β : Type} {W : Wire G}
open MoulinMajority.Sealed.Core (sendP begun)
variable {g : Fix G} {i : Party G} {K : Keys G} {κ : Ring G} {rid th : Dig}

abbrev heard (g : Fix G) (x : Hashed G) : (Hashed G ⊕ (Party G × Source) ⊕ (Party G → Ct)) × Dig := (.inl x, base g (.hash x))
theorem lefts_hash (x s) : lefts g i (old κ (want (.hash x))) s = (base g (.hash x), { s with seen := heard g x :: s.seen }) := runs_wish ..
theorem opened_sent (σ : Streams G) (t : Task G) : (opened σ t i).1.1 = .sent (bodyOf (opened σ t i).1.1) := by
  obtain ⟨b, k, e⟩ := second_deal t i
  simp only [opened, e]; rfl
theorem via_call {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (r : (x : Q) → Prog Q' R' (R x)) (x : Q) : (call x).via r = r x :=
  (show r x >>= pure = _ from bind_pure _)
/-- The streams and the deal, over any answers that give the streams σ. -/
theorem goes_deal {I R} (rf : ∀ s, R s s) (tr : ∀ a b c, R a b → R b c → R a c) {r : (x : Need G) → Acts G x.Ans} {t : Task G} {σ : Streams G}
    {D : Party G → Mid G → Prop} (h : ∀ j, Goes g i I R (r (.stream t j true)) (σ j).1 (D j) ∧ Goes g i I R (r (.stream t j false)) (σ j).2 fun _ => True)
    (up : ∀ j s s', D j s → R s s' → D j s') : Goes g i I R ((dealt i t).via r) (opened σ t i) fun s => ∀ j, D j s := by
  unfold dealt
  rw [Common.via_bind, Common.via_each]
  refine (Goes.bind tr (Goes.each rf tr (v := σ) (D := D) (fun j => ?_) up) (Goes.same rf fun s _ => ?_) fun s s' d u j => up j s s' (d j) u).imp fun _ u => u.1
  · rw [Common.via_bind]
    refine (Goes.bind (b := σ j) (D' := fun _ => True) tr (p := (call (Need.stream t j true)).via r) (a := (σ j).1) (D := D j)
      (by rw [via_call]; exact (h j).1) ?_ (up j)).imp fun _ u => u.1
    rw [Common.via_bind]
    exact (Goes.bind tr (p := (call (Need.stream t j false)).via r) (a := (σ j).2) (D := fun _ => True)
      (by rw [via_call]; exact (h j).2) (Goes.same rf fun _ _ => rfl) fun _ _ _ _ => trivial).imp fun _ _ => trivial
  · rw [Common.via_bind]
    exact (congrArg (fun p => lefts g i (p >>= _) s) (send_plain r σ t)).trans rfl
theorem begin_deal {l : Shares G} {t : Task G} {level c} (ad : Admits i l t) : Sessions.step (V := Unit) level i l c {} 0 (.inl (.other (.task t))) = dealt i t := by
  show Sessions.begin t i l {} = _
  unfold Sessions.begin dealt
  rw [if_pos ⟨rfl, ad⟩]
  refine congrArg _ (funext fun keys => ?_)
  cases t.plan.party t i <;> rfl
/-- The reply to round 1 of a batch, over the service. -/
theorem left_begin (hi : i ∉ G.corrupt) {t u n l nonces list} {s : Mid G} (ad : Admits i l t) (ok : list i = base g (.hash (.part 0 0 none)) ∧ nonces i = n)
    (e₁ : rid = base g (.hash (.rid t (only t.parties nonces)))) (e₂ : th = base g (.hash (.view rid {} (only t.parties list)))) :
    let s₁ : Mid G := { s with seen := heard g (.view rid {} (only t.parties list)) :: heard g (.rid t (only t.parties nonces)) :: heard g (.part 0 0 none) :: s.seen }
    let y := opened (Sealed.Core.streams (narrow g) (keysOf g K i κ) i rid) t i
    Clear i K κ rid th s₁ → ∃ s', Noted i κ rid th s₁ s' ∧
      lefts g i (old κ (Proc.begin { t := t, source := u, nonce := n } i (formOf W) l nonces list)) s =
        (some (.deal (bodyOf y.1.1) ((places t i).map fun c => base g (.bindSeed (cellAt g (.seeds i u th) c) n i c))
          ((partners t i).map fun j => base g (.bindKey (rk g K i κ rid j) rid (pairOf i j))),
          { t := t, source := u, nonce := n, rid := rid, first := th, th := th, memory := y.2 }), s') := by
  intro s₁ y cl
  have rf := Noted.refl (i := i) (κ := κ) (rid := rid) (th := th)
  have tr := Noted.trans (i := i) (κ := κ) (rid := rid) (th := th)
  have pub (x : Point G) (v) (e : ∀ s : Mid G, s.askAt g true x = v) : Goes g i (Clear i K κ rid th) (Noted i κ rid th) (old κ (want (.pub x))) v fun _ => True :=
    Goes.same rf fun s _ => (runs_wish ..).trans ((does_pub ..).trans (by rw [e]))
  have d := goes_deal (g := g) (i := i) (I := Clear i K κ rid th) rf tr (r := fun x => old κ (needs i rid th th x)) (t := t)
    (σ := Sealed.Core.streams (narrow g) (keysOf g K i κ) i rid) (D := fun _ _ => True) (fun j => ⟨
      ((goes_key hi j).bind tr (f := fun k => old κ (want (.pub (.streams k i j)))) (pub _ _ fun _ => rfl) fun _ _ _ _ => trivial).imp fun _ _ => trivial,
      ((goes_key hi j).bind tr (f := fun k => old κ (want (.pub (.streams k j i)))) (pub _ _ fun _ => rfl) fun _ _ _ _ => trivial).imp fun _ _ => trivial⟩)
    fun _ _ _ _ _ => trivial
  obtain ⟨s₂, a₂, c₂, r₂, -⟩ := d s₁ cl
  obtain ⟨s₃, a₃, c₃, r₃, -⟩ := goes_seeds (g := g) u s₂ c₂
  obtain ⟨s₄, a₄, c₄, r₄, -⟩ := Goes.mapM rf tr (f := fun c => old κ (want (.pub (.bindSeed (cellAt g (.seeds i u th) c) n i c))))
    (v := fun c => base g (.bindSeed (cellAt g (.seeds i u th) c) n i c)) (fun c => pub _ _ fun _ => rfl) (places t i) s₃ c₃
  obtain ⟨s₅, a₅, -, r₅, -⟩ := Goes.mapM rf tr (f := fun j => wish (.old κ (.runKey j rid)) >>= fun k => old κ (want (.pub (.bindKey k rid (pairOf i j)))))
    (v := fun j => base g (.bindKey (rk g K i κ rid j) rid (pairOf i j)))
    (fun j => ((goes_key hi j).bind tr (pub _ _ fun _ => rfl) fun _ _ _ _ => trivial).imp fun _ _ => trivial) (partners t i) s₄ c₄
  refine ⟨s₅, tr _ _ _ r₂ (tr _ _ _ r₃ (tr _ _ _ r₄ r₅)), ?_⟩
  unfold Proc.begin
  rw [old_bind, lefts_then _ (lefts_hash ..), if_neg (by simp [ok.1, ok.2]), old_bind, lefts_then _ (lefts_hash ..), ← e₁, old_bind, lefts_then _ (lefts_hash ..), ← e₂,
    old_bind, Proc.inner, begin_deal ad, old, Common.via_via]
  refine (lefts_then _ a₂).trans ?_
  rw [old_bind]
  refine (lefts_then _ a₃).trans ?_
  rw [old_bind, old_mapM]
  refine (lefts_then _ a₄).trans ?_
  rw [old_bind, old_mapM]
  simp only [old_bind]
  refine (lefts_then _ a₅).trans ?_
  rw [opened_sent]; rfl

/-! ## The start of a key run -/
section Flows
variable (K i κ rid) (sure : Party G → Bool)
def Even (s : Mid G) : Prop := s.keys = K ∧ (rid, false) ∉ s.kinds ∧ ∀ j ∉ G.corrupt, s.True i j (κ j) rid ↔ sure j
def Marked (s s' : Mid G) : Prop := ∃ ks tr os, s' = { s with kinds := ks ++ s.kinds, truth := s.truth ++ tr, offs := os ++ s.offs } ∧ (∀ y ∈ ks, y = (rid, true)) ∧
  (∀ y ∈ tr, ∃ j ∉ G.corrupt, sure j ∧ y = ((rid, pairOf i j), κ j)) ∧ ∀ y ∈ os, ∃ j ∉ G.corrupt, ¬ sure j ∧ y = (rid, pairOf i j, κ j)
def Seen' (j : Party G) (s : Mid G) : Prop := j ∉ G.corrupt → if sure j then s.truth.lookup (rid, pairOf i j) = some (κ j) else (rid, pairOf i j, κ j) ∈ s.offs
variable {K i κ rid sure}
theorem Marked.refl (s : Mid G) : Marked i κ rid sure s s := ⟨[], [], [], by simp, nofun, nofun, nofun⟩
theorem Marked.trans (a b c : Mid G) (h : Marked i κ rid sure a b) (h' : Marked i κ rid sure b c) : Marked i κ rid sure a c := by
  obtain ⟨ks, ns, os, rfl, u, v, x⟩ := h
  obtain ⟨ks', ns', os', rfl, u', v', x'⟩ := h'
  exact ⟨ks' ++ ks, ns ++ ns', os' ++ os, by simp, fun y m => (List.mem_append.1 m).elim (u' y) (u y), fun y m => (List.mem_append.1 m).elim (v y) (v' y),
    fun y m => (List.mem_append.1 m).elim (x' y) (x y)⟩
theorem Seen'.up (j) (s s' : Mid G) (h : Seen' i κ rid sure j s) (r : Marked i κ rid sure s s') : Seen' i κ rid sure j s' := fun hj => by
  obtain ⟨ks, ns, os, rfl, -⟩ := r
  have := h hj
  split_ifs at this ⊢
  · show (s.truth ++ ns).lookup _ = _
    rw [List.lookup_append, this]; rfl
  · exact List.mem_append_right _ this
theorem goes_flow (o : Origin G) (j : Party G) (out : Bool) : let σ := (early g o.x.i o.x.rid + shift g K o) j
    Goes g o.x.i (Even o.x.i K o.ring o.x.rid o.sure) (Marked o.x.i o.ring o.x.rid o.sure) (wish (.flow j (o.ring j) o.x.rid out)) (if out then σ.1 else σ.2)
      (Seen' o.x.i o.ring o.x.rid o.sure j) := by
  rintro σ s ⟨rfl, a, b⟩
  have nc : (o.x.rid, false) ∉ (s.note o.x.rid true).kinds := by simpa [Mid.note] using a
  have key {k : Party G} (n : k ≠ j) : ((o.x.rid, pairOf o.x.i k) == (o.x.rid, pairOf o.x.i j)) = false := beq_false_of_ne fun e => n (pair_inj (Prod.mk.inj e).2)
  by_cases hj : j ∈ G.corrupt
  · refine ⟨s.note o.x.rid true, ?_, ⟨rfl, nc, b⟩, ⟨[_], [], [], by simp [Mid.note], fun y m => List.mem_singleton.1 m, nofun, nofun⟩, fun u => (u hj).elim⟩
    rw [lefts, runs_wish, does_flow]; dsimp only
    rw [if_neg (fun u => a u.2), if_neg (fun u => u.2 hj), runAt_open s hj]
    cases out <;> simp [σ, early, shift, hj] <;> rfl
  by_cases c : o.sure j
  · have t := (b j hj).2 c
    have look : (s.truth ++ [((o.x.rid, pairOf o.x.i j), o.ring j)]).lookup (o.x.rid, pairOf o.x.i j) = some (o.ring j) := by
      rw [List.lookup_append]; rcases t with t | t
      · rw [t]; rfl
      · rw [t.1]; simp
    refine ⟨{ s.note o.x.rid true with truth := s.truth ++ [((o.x.rid, pairOf o.x.i j), o.ring j)] }, ?_, ⟨rfl, nc, fun k hk => ?_⟩,
      ⟨[_], [_], [], rfl, fun y m => List.mem_singleton.1 m, fun y m => ⟨j, hj, c, List.mem_singleton.1 m⟩, nofun⟩, fun _ => by rw [if_pos c]; exact look⟩
    · rw [lefts, runs_wish, does_flow]; dsimp only
      rw [if_neg (fun u => a u.2), if_pos ⟨rfl, hj⟩, if_pos t]
      cases out <;> simp [σ, early, shift, hj, c]
    · by_cases e : k = j
      · subst e; exact ⟨fun _ => c, fun _ => .inl look⟩
      · rw [← b k hk]
        have : (s.truth ++ [((o.x.rid, pairOf o.x.i j), o.ring j)]).lookup (o.x.rid, pairOf o.x.i k) = s.truth.lookup (o.x.rid, pairOf o.x.i k) := by
          rw [List.lookup_append, List.lookup_cons, key e]; simp
        unfold Mid.True; dsimp only; rw [this]; rfl
  · have t : ¬ s.True o.x.i j (o.ring j) o.x.rid := fun u => c ((b j hj).1 u)
    refine ⟨{ s.note o.x.rid true with offs := (o.x.rid, pairOf o.x.i j, o.ring j) :: s.offs }, ?_, ⟨rfl, nc, fun k hk => ?_⟩,
      ⟨[_], [], [_], by simp [Mid.note], fun y m => List.mem_singleton.1 m, nofun, fun y m => ⟨j, hj, c, List.mem_singleton.1 m⟩⟩, fun _ => by rw [if_neg c]; exact .head _⟩
    · rw [lefts, runs_wish, does_flow]; dsimp only
      rw [if_neg (fun u => a u.2), if_pos ⟨rfl, hj⟩, if_neg t]
      cases out <;> simp [σ, early, shift, hj, c]
    · by_cases e : k = j
      · subst e; exact ⟨fun u => u.elim (fun u => (t (.inl u)).elim) fun u => (u.2.1 (.head _)).elim, fun u => (c u).elim⟩
      · rw [← b k hk]
        exact or_congr_right (and_congr_right fun _ => and_congr_left fun _ => not_congr
          ⟨fun m => (List.mem_cons.1 m).resolve_left fun u => e (pair_inj (Prod.mk.inj (Prod.mk.inj u).2).1), .tail _⟩)
end Flows
abbrev handed (g : Fix G) (c : Party G → Ct) : (Hashed G ⊕ (Party G × Source) ⊕ (Party G → Ct)) × Dig := (.inr (.inr c), extraAt g (.base (.cts c)))
/-- The reply to round 1 of a key run, over the service. -/
theorem left_greet (o : Origin G) {κ₀ sent nonces cts list} {s : Mid G} (ok : list o.x.i = extraAt g (.base (.cts (only (mates o.x.i o.t) cts))) ∧ nonces o.x.i = o.x.nonce)
    (e₁ : o.x.rid = base g (.hash (.rid o.t (only (everyone o.t) nonces)))) (e₂ : o.x.th = base g (.hash (.view o.x.rid {} (only (everyone o.t) list))))
    (e₃ : o.ring = ringAfter o.x.i o.t κ₀ sent cts) :
    let s₁ : Mid G := { s with
      seen := heard g (.view o.x.rid {} (only (everyone o.t) list)) :: heard g (.rid o.t (only (everyone o.t) nonces)) :: handed g (only (mates o.x.i o.t) cts) :: s.seen
      took := List.ofFn (only (mates o.x.i o.t) cts) ++ s.took }
    let y := opened (early g o.x.i o.x.rid + shift g K o) o.t o.x.i
    Even o.x.i K o.ring o.x.rid o.sure s₁ → ∃ s', Even o.x.i K o.ring o.x.rid o.sure s' ∧ Marked o.x.i o.ring o.x.rid o.sure s₁ s' ∧
      (∀ j, Seen' o.x.i o.ring o.x.rid o.sure j s') ∧
      lefts g o.x.i (Seat.greet o.x.i ⟨{ t := o.t, source := o.x.s, nonce := o.x.nonce }, κ₀, o.share, sent⟩ nonces cts list) s =
        (some (.deal (bodyOf y.1.1) [] [], ⟨{ t := o.t, source := o.x.s, nonce := o.x.nonce, rid := o.x.rid, first := o.x.th, th := o.x.th, memory := y.2 },
          o.ring, o.share, sent⟩, none), s') := by
  intro s₁ y ev
  let c : Seat G := ⟨{ t := o.t, source := o.x.s, nonce := o.x.nonce, rid := o.x.rid, first := o.x.th, th := o.x.th }, o.ring, o.share, sent⟩
  obtain ⟨s₂, a₂, c₂, r₂, d₂⟩ := goes_deal (g := g) (i := o.x.i) Marked.refl Marked.trans (r := c.needs o.x.i o.x.th o.x.th) (t := o.t)
    (σ := early g o.x.i o.x.rid + shift g K o) (fun j => ⟨goes_flow o j true, (goes_flow o j false).imp fun _ _ => trivial⟩) Seen'.up s₁ ev
  refine ⟨s₂, c₂, r₂, d₂, ?_⟩
  unfold Seat.greet
  rw [lefts_then _ ((runs_wish ..).trans (does_cts ..)), if_neg (by simp [ok.1, ok.2]), lefts_then _ (lefts_hash ..), ← e₁, lefts_then _ (lefts_hash ..), ← e₂]
  have : (fun j => if j ∈ mates o.x.i o.t then some (if o.x.i < j then (o.t, sent j, cts j) else (o.t, cts j, sent j)) else κ₀ j) = o.ring := e₃.symm
  dsimp only; rw [this, lefts_then _ a₂, opened_sent]; rfl
end MoulinMajority.Sealed.Keys.Core.First

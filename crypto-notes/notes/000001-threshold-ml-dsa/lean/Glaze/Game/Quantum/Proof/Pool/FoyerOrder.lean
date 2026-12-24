import Glaze.Game.Quantum.Proof.Pool.Foyer
/-! # The caller of the desk makes a commitment once, and shows it after that -/
noncomputable section
namespace Glaze.Game.Quantum.Pool.Foyer
open Common hiding Vec box
open Common.Threshold Common.KeyOnly Function Classical JointTest _root_.Quantum
open _root_.Quantum.Extract (Call)
open Finset hiding image
open Hybrid (Mid KeyOp SecOp TossOp PadOp CoinOp Rest Up CoinSt Seat upper coinLayer calling Point)
open Sessions.Desks (Hid hid won)
open scoped ENNReal
variable {Γ : Setting} {α Z : Type} {V : Z → Type} {C : Finset (Party Γ.ρ)}
open Sess (Runs)
open Sessions.Cutting (Duty)
open Sessions.Cutting.Duty
variable {Qa Qs Qr : ℕ} {X : Type} {RX : X → Type} {S S' : Set (Label Γ)} {u u' : Up Γ}

variable (RX) in
/-- The same discipline above the desk. -/
def restDuty : Duty (Two RX (Rest.Ans (Γ := Γ))) (Set (Label Γ)) where
  pre | .inr (.inr (.inl (.make h _))), S => h ∉ S | .inr (.inr (.inl (.show h))), S => h ∈ S | _, _ => True
  next | .inr (.inr (.inl (.make h _))), S => insert h S | _, S => S
  fair _ _ := True
abbrev baseDuty (Γ : Setting) := restDuty (Γ := Γ) fun _ : PadOp Γ => Coin
abbrev lowDuty (Γ : Setting) := restDuty (Γ := Γ) (CoinOp.Ans (Γ := Γ))
section
variable {Q μ β : Type} {R : Q → Type} {d : Duty R μ}
abbrev Idles (d : Duty R μ) (p : Prog Q R α) : Prop := Runs d.Idle (fun _ => True) p
theorem idle_each {n} {f : Fin n → Prog Q R α} (e : ∀ j, Idles d (f j)) : Idles d (each n f) := (Runs.each e).mono (fun _ => id) fun _ _ => trivial
theorem idle_members {T : Finset (Party Γ.ρ)} {a : α} {f : Party Γ.ρ → Prog Q R α} (e : ∀ j, Idles d (f j)) : Idles d (forMembers T a f) :=
  idle_each fun j => Runs.ite (fun _ => e j) fun _ => trivial
theorem idle_then {p : Prog Q R α} {f : α → Prog Q R β} {m P} (h : Idles d p) (e : ∀ a, d.Tracks (f a) m P) : d.Tracks (p >>= f) m P :=
  Tracks.idle_bind h fun a _ => e a
theorem idle_map {p : Prog Q R α} {f : α → β} {m} {P : β → μ → Prop} (h : Idles d p) (e : ∀ a, P (f a) m) : d.Tracks (f <$> p) m P := idle_then h e
end

/-! ## The desk and the coins -/
theorem idle_read (y) : Idles (duty V C) (tell (.read y)) := Runs.call fun _ => ⟨trivial, rfl⟩
theorem idle_pub (z : Ora₂ Γ) : Idles (duty V C) (pub z) := by cases z <;> exact idle_read _
theorem tracks_route (K : Keys Γ) (x) (h : (baseDuty Γ).pre x S) : (duty V C).Tracks (route K x) S fun _ S' => S' = (baseDuty Γ).next x S := by
  have still {δ : Type} {p : At V C δ} (e : Idles (duty V C) p) : (duty V C).Tracks p S fun _ S' => S' = S := (Tracks.idle e).mono fun _ _ e => e.2
  have pair (a b y zero) : Idles (duty V C) (pair K a b y zero) := by
    unfold Foyer.pair; split_ifs
    exacts [trivial, Runs.call fun _ => ⟨trivial, rfl⟩, Runs.map (idle_read _)]
  rcases x with ⟨id, a, b, n⟩ | x | x | x
  · exact still (pair ..)
  · cases x with
    | ora z => cases z <;> exact still (idle_read _)
    | pub z => exact still (idle_pub z)
    | key => rfl
    | _ => exact still (pair ..)
  · cases x
    exacts [still (idle_read _), ⟨h, fun _ _ => rfl⟩, ⟨h, fun _ _ => rfl⟩, rfl]
  · cases x
    exacts [still (idle_pub _), rfl, rfl]
theorem tracks_via (K : Keys Γ) {p : Prog _ _ α} {P} (h : (baseDuty Γ).Tracks p S P) : (duty V C).Tracks (p.via (route K)) S P := by
  induction p generalizing S with
  | ret a => exact h
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact (tracks_route K x h.1).bind fun r _ e => e ▸ ih r (h.2 r trivial)
def Took (c : CoinSt Γ) (i : Party Γ.ρ) (id : B32) : Prop := ∃ p, c.coins id = some p ∧ i ∈ p.taken
/-- A pool is taken once by each party. -/
def Once (c c' : CoinSt Γ) : (x : CoinOp Γ ⊕ Rest Γ) → Two CoinOp.Ans Rest.Ans x → Prop
  | .inl (.take i id ..), r => r ≠ none → ¬ Took c i id ∧ Took c' i id
  | _, _ => True
theorem tracks_coins (x) (c : CoinSt Γ) (h : (lowDuty Γ).pre x S) : (baseDuty Γ).Tracks (coinLayer (R := Rest.Ans) C false x c) S fun r S' =>
    S' = (lowDuty Γ).next x S ∧ (∀ i id, Took c i id → Took r.2 i id) ∧ Once c r.2 x r.1 := by
  have part (p id i n) : Idles (baseDuty Γ) (Hybrid.part C p id i n) := Runs.map (idle_members fun _ => Runs.call fun _ => ⟨trivial, rfl⟩)
  rcases x with (⟨id, T, B, last, named⟩ | ⟨i, id, T, B⟩ | _ | ⟨i, id, n⟩ | ⟨i, id, n⟩ | _) | x
  · refine fun r hr => ⟨rfl, fun i id' ⟨p, e, m⟩ => ?_, trivial⟩
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
    refine ⟨p, ?_, m⟩
    dsimp only
    split_ifs with w
    · exact (update_of_ne (fun d => by rw [d, w.2.1] at e; cases e) ..).trans e
    · exact e
  · intro r hr
    simp only [ideal₂] at hr
    rcases e : c.coins id with _ | p <;> simp only [e] at hr
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact ⟨rfl, fun _ _ => _root_.id, fun w => (w rfl).elim⟩
    split_ifs at hr with w
    · obtain ⟨v, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
      obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
      refine ⟨rfl, fun i' id' ⟨p', e', m⟩ => ?_, fun _ => ⟨fun ⟨p', e', m⟩ => ?_, _, update_self .., mem_insert_self ..⟩⟩
      · by_cases d : id' = id
        · subst d; cases e.symm.trans e'; exact ⟨_, update_self .., mem_insert_of_mem m⟩
        · exact ⟨p', (update_of_ne d ..).trans e', m⟩
      · cases e.symm.trans e'; exact w.2.2.2 m
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact ⟨rfl, fun _ _ => _root_.id, fun w => (w rfl).elim⟩
  · exact ⟨trivial, fun _ _ => ⟨rfl, fun _ _ => _root_.id, trivial⟩⟩
  · rw [coinLayer]
    rcases c.coins id with _ | p
    · exact ⟨rfl, fun _ _ => _root_.id, trivial⟩
    · rw [Option.elim_some]; split
      exacts [idle_map (part ..) fun _ => ⟨rfl, fun _ _ => _root_.id, trivial⟩, ⟨rfl, fun _ _ => _root_.id, trivial⟩]
  · rw [coinLayer]
    rcases c.coins id with _ | p
    · exact ⟨rfl, fun _ _ => _root_.id, trivial⟩
    · rw [Option.elim_some]; split_ifs
      exacts [idle_map (idle_each fun _ => part ..) fun _ => ⟨rfl, fun _ _ => _root_.id, trivial⟩, ⟨rfl, fun _ _ => _root_.id, trivial⟩]
  · exact ⟨rfl, fun _ _ => _root_.id, trivial⟩
  · rcases x with x | x | x <;> cases x <;> exact ⟨h, fun _ _ => ⟨rfl, fun _ _ => _root_.id, trivial⟩⟩

/-! ## Seats -/
/-- The step from which a commitment of the kind is made. -/
def due (k : Fin 3) : ℕ := if k = 2 then 5 else 1
def Fit (u : Up Γ) (S : Set (Label Γ)) : Prop := ∀ k id i, (k, id, i) ∈ S ↔ ∃ p, u.seats i id = some p ∧ due k ≤ p.step
/-- The seats fit what was made, and no seat is new. -/
def Kept (u u' : Up Γ) (S : Set (Label Γ)) : Prop := Fit u' S ∧ ∀ i id, u'.seats i id ≠ none → u.seats i id ≠ none
variable {i : Party Γ.ρ} {id : B32} {p p' : Seat Γ}
theorem seats_sit (i' id') : (u.sit i id p).seats i' id' = if i' = i ∧ id' = id then some p else u.seats i' id' := by
  simp only [Up.sit, update_apply]
  by_cases a : i' = i
  · subst a; simp [update_apply]
  · simp [a]
theorem Fit.sit (h : Fit u S) (e : u'.seats = (u.sit i id p').seats) (same : ∀ k id' i', ¬ (i' = i ∧ id' = id) → ((k, id', i') ∈ S' ↔ (k, id', i') ∈ S))
    (own : ∀ k, (k, id, i) ∈ S' ↔ due k ≤ p'.step) : Fit u' S' := fun k id' i' => by
  rw [e, seats_sit]; split_ifs with c
  · obtain ⟨rfl, rfl⟩ := c; simpa using own k
  · rw [same k id' i' c]; exact h ..
theorem Fit.at (h : Fit u S) (hp : u.seats i id = some p) (k) : (k, id, i) ∈ S ↔ due k ≤ p.step := by simpa [hp] using h k id i
theorem Fit.kept (h : Fit u S) (hp : u.seats i id = some p) (e : u'.seats = (u.sit i id p').seats)
    (same : ∀ k id' i', ¬ (i' = i ∧ id' = id) → ((k, id', i') ∈ S' ↔ (k, id', i') ∈ S)) (own : ∀ k, (k, id, i) ∈ S' ↔ due k ≤ p'.step) : Kept u u' S' :=
  ⟨h.sit e same own, fun i' id' n => by
    rw [e, seats_sit] at n; split_ifs at n with c
    exacts [by rw [c.1, c.2, hp]; nofun, n]⟩
theorem Fit.step (h : Fit u S) (hp : u.seats i id = some p) (e : u'.seats = (u.sit i id p').seats) (a : 1 ≤ p.step ↔ 1 ≤ p'.step)
    (b : 5 ≤ p.step ↔ 5 ≤ p'.step) : Kept u u' S :=
  h.kept hp e (fun _ _ _ _ => .rfl) fun k => (h.at hp k).trans (by unfold due; split_ifs; exacts [b, a])
theorem Fit.still (h : Fit u S) (e : u'.seats = u.seats) : Kept u u' S := ⟨fun k id i => e ▸ h k id i, fun _ _ => e ▸ _root_.id⟩
theorem idle_coin (x : CoinOp Γ) : Idles (lowDuty Γ) (Hybrid.coin x) := Runs.call fun _ => ⟨trivial, rfl⟩
theorem idle_keyed (x : KeyOp Γ) : Idles (lowDuty Γ) (Hybrid.keyed x) := Runs.call fun _ => ⟨trivial, rfl⟩
theorem idle_toss (x : TossOp Γ) : Idles (lowDuty Γ) (Hybrid.toss x) := Runs.call fun _ => ⟨trivial, rfl⟩
theorem idle_oracle (z : Ora₂ Γ) : Idles (lowDuty Γ) (Hybrid.oracle z) := by cases z <;> exact Runs.call fun _ => ⟨trivial, rfl⟩
theorem tracks_completing (tr id p) (h : Kept u u' S) : (lowDuty Γ).Tracks (Hybrid.completing C tr id p u') S fun r => Kept u r := by
  refine ⟨trivial, fun _ _ => ?_⟩
  show (lowDuty Γ).Tracks (dite ..) S _
  split
  · exact idle_then (idle_coin _) fun _ => idle_then (idle_toss _) fun _ => h
  · exact h
theorem tracks_pooling (tr tr' x) (h : Fit u S) (hp : u.seats i id = some p) :
    (lowDuty Γ).Tracks (Hybrid.pooling C i tr id p { u with tr := tr' } x) S fun r => Kept u r.2 := by
  have stay : Kept u { u with tr := tr' } S := h.still rfl
  cases x <;> simp only [Hybrid.pooling]
  case pool2 lines =>
    refine Tracks.ite (fun c => ⟨(h.at hp 0).2 c.1.ge, fun _ _ => Tracks.map (tracks_completing _ _ _ ?_)⟩) fun _ => Tracks.map (tracks_completing _ _ _ stay)
    exact h.step hp rfl (by simp [c.1]) (by simp [c.1])
  case pool3 =>
    exact idle_then (idle_members fun _ => idle_oracle _) fun _ => Tracks.ite (fun c => idle_then (idle_oracle _) fun _ => idle_then (idle_oracle _) fun _ =>
      idle_then (idle_coin _) fun _ => h.step hp rfl (by simp [c.1]) (by simp [c.1])) fun _ => stay
  case pool4 => exact Tracks.ite (fun c => ⟨(h.at hp 1).2 (by simp [due, c]), fun _ _ => h.step hp rfl (by simp [c]) (by simp [c])⟩) fun _ => stay
  case pool5 =>
    refine idle_then (idle_members fun _ => idle_oracle _) fun _ => Tracks.ite (fun c => idle_then (idle_oracle _) fun _ =>
      idle_then (idle_each fun _ => idle_oracle _) fun _ => idle_then (idle_oracle _) fun _ => idle_then (idle_members fun _ => idle_keyed _) fun _ =>
        ⟨mt (h.at hp 2).1 (by simp [due, c.1]), fun _ _ => h.kept hp rfl (fun k id' i' n => ?_) fun k => ?_⟩) fun _ => stay
    · exact ⟨fun m => m.resolve_left fun e => n (by cases e; exact ⟨rfl, rfl⟩), .inr⟩
    · refine ⟨fun _ => by unfold due; split_ifs <;> simp, fun _ => ?_⟩
      by_cases a : k = 2
      exacts [.inl (by rw [a]), .inr ((h.at hp k).2 (by simp [due, a, c.1]))]
  case pool6 => exact Tracks.ite (fun c => ⟨(h.at hp 2).2 c.1.ge, fun _ _ => h.step hp rfl (by simp [c.1]) (by simp [c.1])⟩) fun _ => stay
  case pool7 =>
    exact idle_then (idle_members fun _ => idle_oracle _) fun _ => Tracks.ite (fun c => Tracks.ite (fun _ => idle_then (idle_coin _) fun _ =>
      idle_then (idle_toss _) fun _ => h.step hp rfl (by simp [c.1]) (by simp [c.1])) fun _ => h.step hp rfl (by simp [c.1]) (by simp [c.1])) fun _ => stay
  all_goals exact stay
theorem tracks_asking (sent x) (h : Fit u S) (n : ∀ id T B, x ≠ .join id T B) :
    (lowDuty Γ).Tracks (Hybrid.asking C Qa Qr i sent x u) S fun r => Kept u r.2 := by
  have stay : Kept u u S := h.still rfl
  rcases x with ⟨id, T, B⟩ | ⟨id, _⟩ | id | id | ⟨id, _⟩ | ⟨id, _⟩ | ⟨id, _⟩ | ⟨id, n, l, ct, c, o⟩
  · exact absurd rfl (n _ _ _)
  all_goals
    simp only [Hybrid.asking, Ask.pool]
    rcases hp : u.seats i id with _ | p
    · exact stay
    try dsimp only
  · refine Tracks.ite (fun c r _ => ⟨mt (h.at hp 0).1 (by simp [due, c]), fun _ _ => ⟨?_, fun _ _ => h.kept hp rfl (fun k id' i' n => ?_) fun k => ?_⟩⟩) fun _ => stay
    · rintro (e | m)
      exacts [(by cases e), absurd ((h.at hp 1).1 m) (by simp [due, c])]
    · exact ⟨fun m => (m.resolve_left fun e => n (by cases e; exact ⟨rfl, rfl⟩)).resolve_left fun e => n (by cases e; exact ⟨rfl, rfl⟩), fun m => .inr (.inr m)⟩
    · refine ⟨?_, fun a => ?_⟩
      · rintro (e | e | m)
        exacts [(by cases e; rfl), (by cases e; rfl), absurd ((h.at hp k).1 m) (by unfold due; split_ifs <;> simp [c])]
      · match k, a with
        | 0, _ => exact .inr (.inl rfl)
        | 1, _ => exact .inl rfl
        | 2, a => simp [due] at a
  · exact stay
  · exact stay
  · exact Tracks.ite (fun _ => idle_map (idle_oracle _) fun _ => stay) fun _ => stay
  · exact Tracks.ite (fun _ => idle_map (idle_coin _) fun _ => stay) fun _ => stay
  · refine Tracks.ite (fun _ => idle_then (idle_oracle _) fun _ => idle_then (idle_coin _) fun _ => ?_) fun _ => stay
    show Kept u (ite ..) S
    split; exacts [h.still rfl, stay]
  · refine Tracks.ite (fun _ => ?_) fun _ => stay
    rcases sent l with _ | _
    exacts [stay, idle_then (idle_oracle _) fun _ => stay]
def Sound (s : Up Γ × CoinSt Γ) (S : Set (Label Γ)) : Prop := Fit s.1 S ∧ ∀ i id, s.1.seats i id ≠ none → Took s.2 i id
theorem tracks_upper (x) {s : Up Γ × CoinSt Γ} (h : Sound s S) :
    (baseDuty Γ).Tracks ((upper C Qa Qr x s.1).serve (coinLayer (R := Rest.Ans) C false) s.2) S fun r => Sound (r.1.2, r.2) := by
  have low {δ : Type} {q : Hybrid.Low Γ δ} {P c} (e : (lowDuty Γ).Tracks q S P) :=
    Tracks.serve (J := fun t => ∀ i id, Took c i id → Took t i id) (fun x t S j pre => (tracks_coins (C := C) x t pre).mono fun _ _ e =>
      ⟨trivial, e.1, fun i id m => e.2.1 i id (j i id m)⟩) e (t := c) fun _ _ => _root_.id
  have stay : Kept s.1 s.1 S := h.1.still rfl
  by_cases j : ∃ i sent id T B, x = .ask i sent (.join id T B)
  · obtain ⟨i, sent, id, T, B, rfl⟩ := j
    rw [upper, Hybrid.asking]
    split
    case isFalse => exact h
    split
    case isFalse => exact h
    rw [serve_seq, Hybrid.coin, serve_call]
    refine (tracks_coins (S := S) (.inl (.take i id T B)) s.2 trivial).bind ?_
    rintro ⟨_ | v, c⟩ _ ⟨rfl, grow, once⟩
    · exact ⟨h.1, fun i id m => grow i id (h.2 i id m)⟩
    have new : s.1.seats i id = none := by_contra fun m => (once nofun).1 (h.2 _ _ m)
    refine Tracks.mono (low (P := fun (r : Bool × Up Γ) S' => Fit r.2 S' ∧ ∀ i' id', r.2.seats i' id' ≠ none → Took c i' id') ?_)
      fun _ _ e => ⟨e.1.1, fun i id m => e.2 i id (e.1.2 i id m)⟩
    refine idle_then (idle_each fun _ => idle_members fun _ => Runs.ite (fun _ => idle_keyed _) fun _ => Runs.map (idle_coin _)) fun _ => ?_
    refine ⟨h.1.sit rfl (fun _ _ _ _ => .rfl) fun k => ?_, fun i' id' m => ?_⟩
    · rw [h.1, new]; unfold due; split_ifs <;> simp
    · change (s.1.sit ..).seats i' id' ≠ none at m
      rw [seats_sit] at m; split_ifs at m with a
      exacts [a.1 ▸ a.2 ▸ (once nofun).2, grow _ _ (h.2 _ _ m)]
  refine (low (P := fun r => Kept s.1 r.2) ?_).mono fun _ _ e => ⟨e.1.1, fun i id m => e.2 i id (h.2 i id (e.1.2 i id m))⟩
  cases x with
  | ora₂ z => exact idle_map (idle_oracle _) fun _ => stay
  | ora | key | mask => exact idle_map (idle_keyed _) fun _ => stay
  | ask i sent x => exact Tracks.ite (fun _ => tracks_asking _ _ h.1 fun _ _ _ e => j ⟨_, _, _, _, _, by rw [e]⟩) fun _ => stay
  | pool i tr id x =>
    rw [upper]; split
    · rcases e : s.1.seats i id with _ | p
      exacts [stay, tracks_pooling _ _ _ h.1 e]
    · exact stay
  | ideal k x =>
    simp only [upper]; split
    · split
      exacts [idle_map (idle_coin _) fun _ => stay, idle_map (idle_coin _) fun _ => stay, fun _ _ => h.1.still rfl]
    · exact stay
  | _ => exact stay
theorem tracks_lobby (K : Keys Γ) (x) (s S) (h : Sound s S) : (duty V C).Tracks (lobby K Qa Qr x s) S fun r => Sound r.2 := by
  have pass (x) : (duty V C).Tracks (passed K Qa Qr x s) S fun r => Sound r.2 := Tracks.map (tracks_via K (tracks_upper x h))
  rcases x with x | y
  swap
  · exact idle_map (idle_read _) fun _ => h
  cases x with
  | ora₂ z => exact idle_map (idle_pub z) fun _ => h
  | pool i tr id x =>
    rw [lobby]
    rcases s.1.seats i id with _ | p
    exacts [h, Tracks.ite (fun _ => pass _) fun _ => h]
  | _ => exact pass _
/-- Around any program, the code above the desk keeps the discipline. -/
theorem orderly (A) : (duty V C).Tracks ((above V C Qa Qs Qr).run A ()) ∅ fun _ _ => True := by
  refine fun u _ => (Tracks.around (h := (above V C Qa Qs Qr).host) (J := fun s => Sound s.2.2) (fun x s S h => Tracks.map ?_) _
    (t := (u, opening C u)) ⟨fun _ _ _ => ⟨False.elim, fun ⟨_, e, _⟩ => (Option.some_ne_none _ e.symm).elim⟩, fun _ _ n => (n rfl).elim⟩).bind
    fun r S h => Tracks.map ((Tracks.around (tracks_lobby _) _ h).mono fun _ _ _ => trivial)
  rcases x with x | z
  exacts [Tracks.map (Tracks.around (tracks_lobby _) _ h), idle_map (idle_read _) fun _ => h]

end Glaze.Game.Quantum.Pool.Foyer

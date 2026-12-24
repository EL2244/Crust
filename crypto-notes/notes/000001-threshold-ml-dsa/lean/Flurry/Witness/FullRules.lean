import Flurry.Witness.FullPath
/-! # The steps and the layer along one path, and the states between the parts of the run -/
noncomputable section
open Common
namespace Flurry.Wit.Full
open Classical Finset Function Setup Strong
variable {G : Setting} {I : SigScheme Bytes fun _ => Out} {K : Kem Bytes (fun _ => Out) PairKey} {Z σ α β : Type} {V : Z → Type}

/-- The act can give a value, and Post holds of it and the state. -/
def Gets (g : (z : Z) → V z) (p : Act σ V α) (s : σ) (Post : α → σ → Prop) : Prop :=
  Can g (fun r => ∃ a, r.1 = some a ∧ Post a r.2) (p.run s)
section
variable {g : (z : Z) → V z} {s : σ}
theorem gets {P : α → σ → Prop} {p : Act σ V α} (h : Does g p s P) : Gets g p s P := can_of_at h
theorem gets_bind {P : β → σ → Prop} {p : Act σ V α} {f : α → Act σ V β} (h : Gets g p s fun a t => Gets g (f a) t P) :
    Gets g (p >>= f) s P := by
  rw [Gets, act_run_bind, can_bind]
  exact Can.mono h (by rintro ⟨_, t⟩ ⟨a, rfl, h⟩; exact h)
theorem gets_sample {P : α → σ → Prop} {q : PMF α} {a : α} (ha : q a ≠ 0) (h : P a s) : Gets g (up (sample q)) s P :=
  ⟨a, ha, a, rfl, h⟩
end
abbrev St (G : Setting) := Mem G × Secrets G
variable {g : (z : Bytes ⊕ GIn G) → Low G z}
section
variable {m : Mem G} {s : Secrets G} {rho : Rho} {A : Mat}
theorem gets_step {c : Code G (Secrets G) (Low G)} {x : Call G} {P : x.Value → St G → Prop}
    (h : Gets g (inner c rho A m x) s fun a t => P a.1 (a.2, t)) : Gets g (step c rho A x) (m, s) P := by
  rw [Gets, step_run, can_map]
  exact Can.mono h (by rintro ⟨_, t⟩ ⟨a, rfl, h⟩; exact ⟨a.1, rfl, h⟩)
/-- A commitment whose opening is 0. -/
theorem gets_close {st v} {P : Dig × Cover → Secrets G → Prop} (hs : s.seed = 0)
    (h : P ((hv g (.commit st 0)).1, v + (hv g (.commit st 0)).2) s) : Gets g (close m st v) s P := by
  refine gets_bind (gets_sample (a := 0) (PMF.mem_support_uniformOfFintype _) (gets ?_))
  simp only [does_bind, does_up, at_call, does_modify, does_pure]
  have e : ({ s with seed := update s.seed m.next 0 } : Secrets G) = s := by
    obtain ⟨p, seed, y, F⟩ := s; obtain rfl : seed = 0 := hs; simp
  rw [e]; exact h
theorem gets_offer {grp i P x} (hi : i ∉ G.C) (hp : s.pair = Mem.named) (hs : s.seed = 0) (hx : G.piece x ≠ 0)
    (h : let o := hv g (.commit (.piece grp i) 0)
      P ((o.1, ofPlain (image A x) + o.2), padded G.T i (modq x.1) fun j => hv g (.pair (m.named i j) (.deal grp i j o.1)))
        (m.afterOffer grp i (o.1, ofPlain (image A x) + o.2), s)) :
    Gets g (step (own' A) rho A (.offer grp i)) (m, s) P := by
  refine gets_step (gets_bind (gets ((does_test _).2 ⟨hi, gets_bind (gets_bind (gets_sample hx (gets_bind (gets_close hs (gets ?_)))))⟩)))
  simp only [does_bind, does_pure]
  exact does_each (fun j => hv g (.pair (m.named i j) (.deal grp i j _))) (fun j => does_paired ⟨by rw [hp], rfl⟩) ⟨_, rfl, h⟩
theorem gets_commit {κ k P x} (hk : m.keys κ = some k) (hs : s.seed = 0) (hx : k.row.nonce x ≠ 0)
    (h : let o := hv g (.commit (k.token k.i) 0)
      P (o.1, full (enc k.row.b (image A x)) + o.2) (m.afterCommit κ (o.1, full (enc k.row.b (image A x)) + o.2),
        { s with y := update s.y m.next (modq x.1) })) :
    Gets g (step (own' A) rho A (.commit κ)) (m, s) P := by
  refine gets_step (gets_bind (gets ((does_need _).2 ⟨k, hk, gets_bind (gets_bind (gets_sample hx (gets_bind (gets ?_))))⟩)))
  exact (does_modify _).2 (gets_close hs ⟨_, rfl, h⟩)
end

/-! ## The layer -/
variable {sk : Party G → I.SK} {dk : Party G → K.DK} {a : Rho × Mat} {S : Strings G K} {ek : Party G → K.EK} {own : Party G → PairKey}
variable (g sk dk a) in
/-- The layer's acts, served by the game below. -/
def under : Wp (Act (Desk G I K) (Below G I K)) (Desk G I K × St G) where
  W p s P := Can g (fun r => ∃ x, r.1.1 = some x ∧ P x (r.1.2, r.2)) ((p.run s.1).serve (keyedBelow sk dk a) s.2)
  pure h := ⟨_, rfl, h⟩
  bind h := by
    rw [act_run_bind, serve_bind', can_bind]
    exact Can.mono h (by rintro ⟨⟨_, e⟩, t⟩ ⟨x, rfl, h⟩; exact h)
  mono h i := Can.mono h (by rintro r ⟨x, e, h⟩; exact ⟨x, e, i _ _ h⟩)
section
variable {d : Desk G I K} {s : St G}
theorem under_get {P} (h : P d (d, s)) : (under g sk dk a).W get (d, s) P := ⟨_, rfl, h⟩
theorem under_modify {P f} (h : P ⟨⟩ (f d, s)) : (under g sk dk a).W (modify f) (d, s) P := ⟨_, rfl, h⟩
theorem under_need {P} {o : Option α} {x : α} (e : o = some x) (h : P x (d, s)) : (under g sk dk a).W (need o) (d, s) P := ⟨_, e, h⟩
theorem under_test {P} {p : Prop} (e : p) (h : P () (d, s)) : (under g sk dk a).W (test p) (d, s) P := ⟨_, if_pos e, h⟩
theorem under_below {x P} (h : Gets g (step (own' a.2) a.1 a.2 x) s fun v t => P v (d, t)) : (under g sk dk a).W (below x) (d, s) P := by
  refine (can_bind' _ _).2 (Can.mono h ?_)
  rintro ⟨_, t⟩ ⟨v, rfl, h⟩; exact ⟨v, rfl, h⟩
theorem under_ext {x : Ext G K} {P v} (e : May (fv g) (keyed sk dk x) v) (h : Can g (fun u => P u (d, s))
    (x.hashed (fun s h i j => call (Sum.inr (keyAt s h i j))) v)) : (under g sk dk a).W (ext x) (d, s) P :=
  (can_bind' _ _).2 ((can_map _ _).2 ((can_bind _ _).2 (can_left (e.can.mono fun _ e => Can.mono (e ▸ h) fun _ h => ⟨_, rfl, h⟩))))
theorem under_encaps {n i j k P v} (e : May (fv g) (K.encaps k) v) (h : P (v.1, g (.inr (keyAt v.2 n i j))) (d, s)) :
    (under g sk dk a).W (ext (.encaps n i j k)) (d, s) P := under_ext (x := .encaps n i j k) e h
theorem under_decaps {n i j c P v} (e : May (fv g) (K.decaps (dk j) c) v) (h : P (g (.inr (keyAt v n i j))) (d, s)) :
    (under g sk dk a).W (ext (.decaps n i j c)) (d, s) P := under_ext (x := .decaps n i j c) e h
theorem under_signs {i m P v} (e : May (fv g) (I.sign (sk i) m) v) (h : P v ({ d with signed := (i, m) :: d.signed }, s)) :
    (under g sk dk a).W (signs i m) (d, s) P := (under g sk dk a).bind (under_modify (under_ext (x := .sign i m) e h))
theorem under_passes {i m u P} (e : May (fv g) (I.verify (d.vk i) m u) True) (h : P () ({ d with passed := (i, m, u) :: d.passed }, s)) :
    (under g sk dk a).W (passes i m u) (d, s) P := by
  have k {Q : Prop → Prop} {p : Common.P Prop} (h : Can (V := fun _ => Out) (fv g) Q p) : Can g (fun r => Q r.1 ∧ r.2 = s)
      ((p.via fun y => (askH y).via fun x => call (Sum.inl x)).serve (keyedBelow sk dk a) s) := by
    induction p with
    | ret a => exact ⟨h, rfl⟩
    | draw q k ih => obtain ⟨b, hb, h⟩ := h; exact ⟨b, hb, ih b h⟩
    | ask z k ih => exact ih _ h
  refine (under g sk dk a).bind (under_get ((under g sk dk a).bind ?_))
  show Can _ _ (Prog.serve _ (_ <$> _) _)
  rw [serve_map, can_map]
  refine (k e.can).mono ?_
  rintro ⟨_, _⟩ ⟨rfl, rfl⟩
  exact ⟨_, rfl, (under g sk dk a).bind (under_test trivial (under_modify h))⟩
end
variable (g sk dk a S ek own) in
/-- The coordinator's moves, served by the layer. -/
def top : Wp (Plan G I K) (Desk G I K × St G) where
  W p s P := Can g (fun r => ∃ x, r.1.1 = some x ∧ P x (r.1.2, r.2))
    ((p.run.serve (fun x => (host S False ek own x).run) s.1).serve (keyedBelow sk dk a) s.2)
  pure h := ⟨_, rfl, h⟩
  bind h := by
    rw [OptionT.run_bind, Option.elimM, serve_bind', serve_bind', can_bind]
    exact Can.mono h (by rintro ⟨⟨_, e⟩, t⟩ ⟨x, rfl, h⟩; exact h)
  mono h i := Can.mono h (by rintro r ⟨x, e, h⟩; exact ⟨x, e, i _ _ h⟩)
theorem top_move {x s P} (h : (under g sk dk a).W (host S False ek own x) s P) : (top g sk dk a S ek own).W (move x) s P := by
  dsimp only [top]
  rw [move, OptionT.run_mk, serve_call]; exact h
/-- The requests that the layer passes on, once the list has the empty name and the parties of D have joined. -/
def Used (D : Finset (Party G)) : Call G → Prop
  | .name .. | .peek | .vouch _ => False | .offer n i | .enter n i .. => n = [] ∧ i ∈ D | _ => True
/-- A way to follow the coordinator's requests against the parties' steps. -/
structure Core (I : SigScheme Bytes fun _ => Out) (K : Kem Bytes (fun _ => Out) PairKey) (g : (z : Bytes ⊕ GIn G) → Low G z)
    (a : Rho × Mat) (D : Finset (Party G)) extends Wp (Plan G I K) (St G) where
  ask : ∀ {x s P}, Used D x → Gets g (step (own' a.2) a.1 a.2 x) s P → W (ask x) s P
variable (g sk dk a S ek own) in
/-- Requests leave the desk as it is. -/
def core (d : Desk G I K) {D : Finset (Party G)} (hd : d.h = some []) (hj : d.joined = D) : Core I K g a D where
  W p s P := (top g sk dk a S ek own).W p (d, s) fun x t => t.1 = d ∧ P x t.2
  pure h := (top g sk dk a S ek own).pure ⟨rfl, h⟩
  bind h := (top g sk dk a S ek own).bind ((top g sk dk a S ek own).mono h (by rintro _ ⟨_, _⟩ ⟨rfl, h⟩; exact h))
  mono h i := (top g sk dk a S ek own).mono h fun _ _ h => ⟨h.1, i _ _ h.2⟩
  ask {x _ _} k u := top_move ((under g sk dk a).bind (under_get ((under g sk dk a).bind (under_test
    (by cases x <;> first | exact k | exact ⟨k.1 ▸ hd, hj ▸ k.2⟩) (under_below (Can.mono u fun _ ⟨v, e, h⟩ => ⟨v, e, rfl, h⟩))))))
section
variable {D : Finset (Party G)} (J : Core I K g a D)
theorem Core.does {x s P} (k : Used D x) (h : Does g (step (own' a.2) a.1 a.2 x) s P) : J.W (Full.ask x) s P := J.ask k (gets h)
theorem Core.hashG {x m s P} (h : P (hv g x) (m, s)) : J.W (Full.ask (.g x)) (m, s) P := J.does trivial (do_h h)
theorem Core.hashH {y m s P} (h : P (fv g y) (m, s)) : J.W (Full.ask (.h y)) (m, s) P := J.does trivial (do_fips h)
theorem Core.got {o : Option α} {x s P} (e : o = some x) (h : P x s) : J.W (got o) s P := e ▸ J.pure h
end

/-! ## The states between the parts -/
variable (g) (e : Roles G) (u : Draws G) (nm : Party G → Party G → PairKey) (st : Party G → Party G → Share) (k : Made G)
/-- The state c is a finished and checked key of party i under the string of k, with a budget of room or more. -/
def Serves (i : Party G) (room : ℕ) (c : Key G) : Prop :=
  c.i = i ∧ c.checked ∧ (∃ v, c.done = some (k.r.pk, v)) ∧ c.vouch k.r.pk = k.r ∧ ∀ l, room ≤ c.budget l
/-- The share of party i, for the streams st. -/
def shareOf (i : Party G) : Share := (∑ j ∈ e.D, rot (byPlace e.D u.turn j) (padded G.T j (modq (u.x j).1) (st j) i)) +
  ∑ j ∈ e.D, rot (byPlace e.D u.turn j) (st j i)
def Base (s : St G) : Prop := s.1.named = nm ∧ s.2.pair = Mem.named ∧ s.2.seed = 0
/-- What the coordinator keeps is true. -/
def Kept : Prop := (k.r.D = e.D ∧ k.r.terms = [] ∧ k.t = key e u ∧ k.r.pk = (PK.of u.a k.t).encode) ∧ k.r.kid = kidAt e g ∧
  ∀ i ∈ e.D, shareAt g (nm i) i [] e.D k.ds (byPlace e.D u.turn) (k.dealt i) = shareOf e u st i ∧
    k.v i = tagAt g (nm i) i [] e.D k.ds k.r (byPlace e.D u.turn) (k.dealt i)
/-- Each maker holds the key with its first budget and its share. -/
def Keyed (s : St G) : Prop := Base nm s ∧ s.1.next = #e.D ∧ ∀ i ∈ e.D,
  (∃ c, s.1.keys (place e.D i) = some c ∧ c.made ∧ Serves k i (initial G.T (G.row #e.D).B #e.D) c) ∧ s.2.F (place e.D i) = shareOf e u st i
/-- Each signer holds the key with the reserve and its share. -/
def Ready (s : St G) : Prop := Base nm s ∧ s.1.next = #e.D + #e.R ∧ ∀ i ∈ e.S,
  (∃ c, s.1.keys (e.key i) = some c ∧ Serves k i e.cost c) ∧ s.2.F (e.key i) = shareOf e u st i
end Flurry.Wit.Full

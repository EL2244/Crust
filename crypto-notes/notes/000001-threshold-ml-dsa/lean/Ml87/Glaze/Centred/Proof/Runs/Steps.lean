import Ml87.Glaze.Centred.Proof.Runs.World
-- A copy of `Glaze.Centred.Proof.Runs.Steps` at the constants of ML-DSA-87.
/-! # Honest key generation: the operations of a party, and the frame of a round -/
noncomputable section
namespace Glaze.Game.Generated.Runs
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical OnEngine Named Keys
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {test : ℕ → Pair → Prop} {own binds : Prop} {u α β γ : Type} {L : PMF γ}

/-! ## Operations -/
/-- The value of a fixed oracle of key generation. -/
abbrev val (g : Fn Γ π) (z : Ora₅ π Γ.ρ) : z.Ans := g (.inr z)
section Ops
variable {H : Host Γ π u} {g : Fn Γ π} {c : Seat Γ π} {i : Party Γ.ρ} {r : Run π Γ.ρ} {v : (Secrets Γ.ρ × Stored D) × Register Γ π × u}
  {w : (Secrets Γ.ρ × Stored D) × Register Γ π × Unit}
theorem sat_code {y P} {w : Register Γ π × u} (a : Sat (lo H c.bad c.i) (route c.i c.k y) w P) : Sat (code H c) (call y) w P := sat_call.2 a
theorem gives_ora {z} {w : Register Γ π × Unit} : Gives (code (fix g) c) (ora₅ (.inr z)) w (val g z) :=
  sat_code (sat_under.2 (sat_map.2 ((gives_fix g (.inr z)).sat ⟨rfl, rfl⟩)))
theorem gives_hashed {z} : Gives (low D test (fix g) c) (hashed z) w (val g z) := sat_under.2 (sat_map.2 (gives_ora.sat ⟨rfl, rfl⟩))
theorem sat_sign {m P} (a : ∀ s ∈ (Env.closed.law (π.sig.sign c.k.1 m)).support, P s v) : Sat (low D test H c) (op₅ (.crypt (.sign m))) v P :=
  sat_under.2 (sat_map.2 (sat_code (by rw [route, byKeys, onOracles, via_closed]; exact sat_closed a)))
theorem sat_encaps {n l ek P} (a : ∀ s ∈ (Env.closed.law (π.kem.encaps ek)).support, P s v) : Sat (low D test H c) (op₅ (.crypt (.encaps n l ek))) v P :=
  sat_under.2 (sat_map.2 (sat_code (by rw [route, byKeys, onOracles, via_closed]; exact sat_closed a)))
theorem gives_verify {l vk m s} : Gives (low D test H c) (op₅ (.crypt (.verify l vk m s))) v (π.checks vk m s) :=
  sat_under.2 (sat_map.2 (sat_code (sat_pure.2 ⟨rfl, rfl⟩)))
theorem gives_decaps {x} : Gives (low D test H c) (op₅ (.crypt (.decaps x))) v (π.opens c.k.2 x) := sat_under.2 (sat_map.2 (sat_code (sat_pure.2 ⟨rfl, rfl⟩)))
theorem sat_describe : Sat (low D test H c) (op₅ .describe) v fun a v' => a = v.2.1.keys ∧ v'.1 = v.1 ∧ v'.2.2 = v.2.2 ∧ v'.2.1.keys = v.2.1.keys :=
  sat_under.2 (sat_map.2 (sat_code (sat_under.2 (sat_pure.2 ⟨rfl, rfl, rfl, rfl⟩))))
theorem sat_toss {P} (a : ∀ x, P (val g (.coin c.i x)) (({ coin := x }, w.1.2), w.2)) : Sat (low D test (fix g) c) (op₅ .toss) w P :=
  sat_under.2 (sat_bind.2 (sat_sample fun x => sat_map.2 (gives_ora.sat (a x))))
theorem gives_coin : Gives (low D test H c) (op₅ (.coin r)) v v.1.1.coin := sat_under.2 (sat_pure.2 ⟨rfl, rfl⟩)
theorem gives_open : Gives (low D test H c) (op₅ (.open r)) v v.1.1.op := sat_under.2 (sat_pure.2 ⟨rfl, rfl⟩)
theorem gives_load {kid} : Gives (low D test H c) (op₅ (.load kid)) v () := sat_under.2 (sat_pure.2 ⟨rfl, rfl⟩)
theorem gives_agree {j out} : Gives (low D test (fix g) c) (op₅ (.agree r j out)) w
    (val g (.agree r.salt (if out then c.i else j) (if out then j else c.i) (r.roots j) (commonSum w.1.1.key {c.i, j}))) :=
  sat_under.2 (sat_map.2 (gives_ora.sat ⟨rfl, rfl⟩))
/-- The pieces and estimates that party `i` draws in the run `r`. -/
def drawn (g : Fn Γ π) (i : Party Γ.ρ) (r : Run π Γ.ρ) : Deal Γ.ρ :=
  let root (G) := val g (.root r.sid G (among r.seeds G)); let p (U : PieceSet Γ.ρ) : Pair := if i ∈ U.1 then 0 else val g (.piece r.salt U (root U.1ᶜ))
  ⟨p, fun G => if i ∉ G ∨ Γ.ρ.noise G = none then 0 else ∑ U with Disjoint U.1 G, p U + val g (.noise r.salt G (root G))⟩
theorem sat_draw {P} (a : P (Clear Γ.Δ test (drawn g c.i r) c.i) (({ w.1.1 with key := drawn g c.i r }, w.1.2), w.2)) :
    Sat (low D test (fix g) c) (op₅ (.draw r)) w P := by
  refine sat_under.2 (sat_bind.2 ((gives_across (v := (drawn g c.i r).piece) fun U => ?_).sat
    (sat_bind.2 ((gives_across (v := (drawn g c.i r).estimate) fun G => ?_).sat (sat_pure.2 a))))) <;> simp only [drawn] <;> split
  exacts [sat_pure.2 ⟨rfl, rfl⟩, sat_bind.2 (gives_ora.sat gives_ora), sat_pure.2 ⟨rfl, rfl⟩,
    sat_bind.2 (gives_ora.sat (sat_map.2 (gives_ora.sat ⟨rfl, rfl⟩)))]
/-- The state that a party stores. -/
def kept (D : Draws Γ.Δ Γ.R) (k : Public) (key : Deal Γ.ρ) (pair : Party Γ.ρ → B32) : (scheme₇ D).State :=
  (signing D).load (((k, {}, { key, pair }), fun _ => none), 0, fun _ => none)
theorem sat_store {kid k x P} (a : P () (({}, update w.1.2 kid (some (kept D k (shift w.1.1.key (centredPair x))
    fun j => val g (.pair kid {c.i, j} (r.roots j))))), w.2)) : Sat (low D test (fix g) c) (op₅ (.store r kid k x)) w P :=
  sat_under.2 (sat_bind.2 ((gives_each (v := fun j => val g (.pair kid {c.i, j} (r.roots j))) fun _ => gives_ora).sat (sat_pure.2 a)))
theorem sat_others {d : β} {f : Party Γ.ρ → Code₅ π Γ β} (P : Party Γ.ρ → β → Prop) (h : ∀ j ≠ i, Sat (low D test H c) (f j) v fun b v' => P j b ∧ v' = v) :
    Sat (low D test H c) (others i d f) v fun b v' => (∀ j ≠ i, P j (b j)) ∧ v' = v :=
  (sat_each (· = v) (fun j b _ => j ≠ i → P j b) (fun j _ e => by
    subst e; split
    · next m => exact (h j (ne_of_mem_erase m)).mono fun _ _ a => ⟨a.2, fun _ => a.1, fun _ _ _ => id⟩
    · next m => exact sat_pure.2 ⟨rfl, fun n => (m (by simp [n])).elim, fun _ _ _ => id⟩) rfl).mono fun _ _ a => ⟨a.2, a.1⟩
variable {reg : Register Γ π} {T : Whole Γ π} {Pre : Fn Γ π → Prop} {s : Secrets Γ.ρ × Stored D}
theorem code_ever {p : Calls₅ π Γ α} {S : Fn Γ π → α → Register Γ π → Prop} (pre : Ever T Pre)
    (h : ∀ g, Pre g → Sat (code (fix g) c) p (reg, ()) fun a w => S g a w.1) :
    Sat (code (ro laws₅) c) p (reg, T) fun a w => Keeps T w.2 ∧ Ever w.2 fun g => Pre g ∧ S g a w.1 :=
  sat_via.1 (sat_serve.1 (sat_ever (S := fun g a => S g a.1 a.2) pre fun g a => sat_serve.2 (sat_via.2 (h g a))))
theorem low_ever {p : Code₅ π Γ α} {S : Fn Γ π → α → Secrets Γ.ρ × Stored D → Register Γ π → Prop} (pre : Ever T Pre)
    (h : ∀ g, Pre g → Sat (low D test (fix g) c) p (s, reg, ()) fun a w => S g a w.1 w.2.1) :
    Sat (low D test (ro laws₅) c) p (s, reg, T) fun a w => Keeps T w.2.2 ∧ Ever w.2.2 fun g => Pre g ∧ S g a w.1 w.2.1 :=
  sat_serve.1 (code_ever (S := fun g a => S g a.1 a.2) pre fun g a => sat_serve.2 (h g a))
/-- A step whose result is the same under all oracles that fit. -/
theorem via_fixed {p : Code₅ π Γ α} {f : α → Code₅ π Γ β} {a s' P} (pre : Ever T Pre)
    (h : ∀ g, Pre g → Sat (low D test (fix g) c) p (s, reg, ()) fun x w => x = a ∧ w.1 = s' ∧ w.2.1 = reg)
    (k : ∀ T', Keeps T T' → Via (low D test (ro laws₅) c) (f a) (s', reg, T') L P) : Via (low D test (ro laws₅) c) (p >>= f) (s, reg, T) L P :=
  (low_ever (S := fun _ x s r => x = a ∧ s = s' ∧ r = reg) pre h).bind_via fun _ ⟨_, _, T'⟩ ⟨e, b⟩ => by
    obtain ⟨_, -, rfl, rfl, rfl⟩ := b.some laws₅
    exact k T' e
/-- The opening of party `i` with the noise `ψ` and the string `b`. -/
def opening (g : Fn Γ π) (i : Party Γ.ρ) (r : Run π Γ.ρ) (key : Deal Γ.ρ) (ψ : Pair) (b : B32) : Opened₅ :=
  (if Γ.ρ.α₀ = none then 0 else modPair (ψ + ∑ U with Deals i U, key.piece U) +
    signed univ i fun j => if j ∈ univ.erase i then if Γ.ρ.α₀ = none then 0 else val g (.mask r.salt {i, j} (r.roots j)) else 0,
    ∑ U, lagrange U (point i) • image r.a.2 (key.piece U), b)
theorem via_commit {f : Dig → Code₅ π Γ α} {S : Fn Γ π → Pair → α → Secrets Γ.ρ × Stored D → Register Γ π → Prop} (pre : Ever T Pre)
    (h : ∀ g, Pre g → ∀ ψ b, let op := opening g c.i r s.1.key ψ b
      Sat (low D test (fix g) c) (f (val g (.commit r.sid c.i op))) (({ s.1 with op }, s.2), reg, ()) fun a w => S g ψ a w.1 w.2.1) :
    Via (low D test (ro laws₅) c) (op₅ (.commit r) >>= f) (s, reg, T) (ownNoise Γ.ρ) fun ψ a w => Keeps T w.2.2 ∧ Ever w.2.2 fun g => S g ψ a w.1 w.2.1 := by
  refine Via.bind (P := fun ψ a w => Keeps T w.2.2 ∧ Ever w.2.2 fun g => Pre g ∧ ∃ b, let op := opening g c.i r s.1.key ψ b
    a = val g (.commit r.sid c.i op) ∧ w.1 = ({ s.1 with op }, s.2) ∧ w.2.1 = reg) (via_under (via_draw fun ψ => code_ever
      (S := fun g (a : Dig × Secrets Γ.ρ × Stored D) x => ∃ b, let op := opening g c.i r s.1.key ψ b; a.1 = val g (.commit r.sid c.i op) ∧ a.2 = ({ s.1 with op }, s.2) ∧ x = reg) pre fun g _ => ?_))
    fun ψ a ⟨s', reg', T'⟩ ⟨k, e⟩ => (low_ever (S := fun g => S g ψ) e ?_).mono fun _ _ x => ⟨k.trans x.1, x.2.mono fun _ y => y.2⟩
  · refine sat_bind.2 ((gives_each (v := fun j => if j ∈ univ.erase c.i then if Γ.ρ.α₀ = none then 0 else val g (.mask r.salt {c.i, j} (r.roots j)) else 0)
      fun j => ?_).sat (sat_bind.2 (sat_sample fun b => sat_map.2 (gives_ora.sat ⟨b, rfl, rfl, rfl⟩))))
    split; split
    exacts [sat_pure.2 ⟨rfl, rfl⟩, gives_ora, sat_pure.2 ⟨rfl, rfl⟩]
  · rintro g ⟨p, b, rfl, rfl, rfl⟩
    exact h g p ψ b
end Ops

/-! ## The states between rounds -/
/-- The keys of all parties. -/
structure Crew (Γ : Setting) (π : Primitives) where (id : Party Γ.ρ → π.sig.PK × π.sig.SK) (kem : Party Γ.ρ → π.kem.EK × π.kem.DK)
def Crew.listed (K : Crew Γ π) : Listed Γ π := fun i => ((K.id i).1, (K.kem i).1)
def Crew.secret (K : Crew Γ π) (i : Party Γ.ρ) : Secret π := ((K.id i).2, (K.kem i).2)
abbrev Crew.Apart (K : Crew Γ π) : Prop := Injective (K.listed · |>.1) ∧ Injective (K.listed · |>.2)
/-- Under these keys signatures pass and ciphertexts open. -/
structure Crew.Sure (K : Crew Γ π) : Prop where
  sign : ∀ i m, ∀ s ∈ (Env.closed.law (π.sig.sign (K.id i).2 m)).support, ∃ t ∈ s, π.checks (K.id i).1 m t
  opens : ∀ i, ∀ c ∈ (Env.closed.law (π.kem.encaps (K.kem i).1)).support, π.opens (K.kem i).2 c.1 = c.2
/-- An input of key generation, with the list `v` in round 2. -/
def Plain (v : Party Γ.ρ → Dig) : Input Γ π → Prop
  | .inl (.keygen ..) => True | .inl _ => False | .inr (.two c _) => c = v | .inr (.session ..) => False | .inr _ => True
def Logged (v : Party Γ.ρ → Dig) (w : Log (scheme₅ π D test own binds)) : Prop := ∀ i run x o n, .step i run x o n ∈ w.events → run = 0 ∧ Plain v x
/-- What all rounds keep. -/
structure Calm (K : Crew Γ π) (v : Party Γ.ρ → Dig) (st : Held₅ π D test own binds) (z : Conf π D test own binds) : Prop where
  tied : Tied st z
  keys : z.shared.keys = K.listed
  secret : ∀ i, (full st z i).1 = K.secret i
  logged : Logged v z.log
abbrev runOf (st : Held₅ π D test own binds) (z : Conf π D test own binds) (i : Party Γ.ρ) := (full st z i).2.1 0
abbrev folder (st : Held₅ π D test own binds) (z : Conf π D test own binds) (i : Party Γ.ρ) := (full st z i).2.2.1
abbrev store (st : Held₅ π D test own binds) (z : Conf π D test own binds) (i : Party Γ.ρ) := (full st z i).2.2.2
abbrev model₅ (π : Primitives) (D : Draws Γ.Δ Γ.R) (test : ℕ → Pair → Prop) (own binds : Prop) (R₀ Qa Qs Qr : ℕ) : Model (scheme₅ π D test own binds) :=
  modelOn D test own binds _ _ _ R₀ Qa Qs Qr
variable {R₀ Qa Qs Qr : ℕ} {K : Crew Γ π} {v : Party Γ.ρ → Dig} {st : Held₅ π D test own binds} {z : Conf π D test own binds} {x : Party Γ.ρ → Input Γ π}
/-- The model lets all parties take their inputs, in any order. -/
def Letting (M : Model (scheme₅ π D test own binds)) (x : Party Γ.ρ → Input Γ π) (w : Log (scheme₅ π D test own binds)) : Prop :=
  (∀ i, Lets M (x i) i w) ∧ ∀ i j w o n, j ≠ i → Lets M (x i) i w → Lets M (x i) i (w.add (.step j 0 (x j) o n))
theorem letting_inr {x : Party Γ.ρ → In₅ π Γ} {w} (h : ∀ i, Plain v (.inr (x i))) : Letting (model₅ π D test own binds R₀ Qa Qs Qr) (fun i => .inr (x i)) w := by
  have a (i w) : Lets (model₅ π D test own binds R₀ Qa Qs Qr) (.inr (x i)) i w := ⟨by have := h i; revert this; cases x i <;> simp [Plain, modelOn], nofun⟩
  exact ⟨fun i => a i w, fun i _ _ _ _ _ _ => a i _⟩
theorem letting_keygen {c a} {w : Log (scheme₅ π D test own binds)} (pos : 0 < R₀) (quiet : ∀ i run x o n, .step i run x o n ∉ w.events) :
    Letting (model₅ π D test own binds R₀ Qa Qs Qr) (fun _ => .inl (.keygen c a)) w := by
  refine ⟨fun i => ⟨lt_of_eq_of_lt (List.countP_eq_zero.2 fun e m => ?_) pos, fun _ t ⟨o, n, m⟩ => quiet _ _ _ _ _ m⟩, fun i j w o n ne l =>
    ⟨lt_of_eq_of_lt (List.countP_cons_of_neg (by simpa using ne)) l.1, fun c t ⟨o, n, m⟩ =>
      (List.mem_cons.1 m).elim (fun m => ne (by injection m with m; exact m.symm)) fun m => l.2 c t ⟨o, n, m⟩⟩⟩
  split
  exacts [(quiet _ _ _ _ _ m).elim, nofun]
/-- **A round.** After the description, party `i` runs `B i`, which draws from `L` and gives `P i`. -/
theorem Calm.round_via {H : Host Γ π u} {M t} (h : Calm K v st z) (plain : ∀ i, Plain v (x i)) (lets : Letting M x z.log)
    (G : u → u → Prop) (rf : ∀ w, G w w) (tr : ∀ a b c, G a b → G b c → G a c) (B : Party Γ.ρ → Listed Γ π → Code₅ π Γ _)
    (e : ∀ i, control₅ i own binds (x i) (runOf st z i).1 (folder st z i) = op₅ .describe >>= B i)
    (P : Party Γ.ρ → γ → Said₅ π Γ → Option (Run π Γ.ρ) × Secrets Γ.ρ → Folder → Stored D → u → Prop)
    (keep : ∀ i a y r f s t t', G t t' → P i a y r f s t → P i a y r f s t')
    (step : ∀ i bad reg t', G t t' → Via (low D test H ⟨bad, i, K.secret i⟩) (B i K.listed) (((runOf st z i).2, store st z i), reg, t') L
      fun a r w => w.2.1 = reg ∧ G t' w.2.2 ∧ P i a r.1 (r.2.1, w.1.1) r.2.2 w.1.2 w.2.2) :
    Via (net H M) (everyone x st) (z, t) (each Γ.ρ.N fun _ => L) fun a r y =>
      Calm K v r.2 y.1 ∧ G t y.2 ∧ ∀ i, P i (a i) (r.1 i) (runOf r.2 y.1 i) (folder r.2 y.1 i) (store r.2 y.1 i) y.2 := by
  refine (Runs.round_via (fun w w' => w'.1.keys = w.1.keys ∧ G w.2 w'.2) (fun _ => ⟨rfl, rf _⟩)
    (fun _ _ _ a b => ⟨b.1.trans a.1, tr _ _ _ a.2 b.2⟩) (fun i a y s t => s.1 = K.secret i ∧ P i a y (s.2.1 0) s.2.2.1 s.2.2.2 t)
    h.tied lets.1 lets.2 (fun i a y s _ _ g p => ⟨p.1, keep _ _ _ _ _ _ _ _ g.2 p.2⟩) fun i bad w g => via_turn ?_).mono fun a r y c =>
      ⟨⟨c.1.tied, c.2.1.1.trans h.keys, fun i => (c.2.2 i).1, fun i run y o n m =>
        (c.1.events _ m).elim (h.logged _ _ _ _ _) fun ⟨j, _, _, e⟩ => by cases e; exact ⟨rfl, plain _⟩⟩, c.2.1.2, fun i => (c.2.2 i).2⟩
  rw [e, h.secret]
  refine sat_describe.bind_via ?_
  rintro _ ⟨_, reg, _⟩ ⟨rfl, rfl, rfl, a⟩
  rw [show w.1.keys = K.listed from g.1.trans h.keys]
  exact (step i bad reg _ g.2).mono fun _ _ _ c => ⟨⟨(congrArg _ c.1).trans (a.trans (g.1.trans h.keys)), c.2.1⟩, h.secret i, by simpa [after] using c.2.2⟩
theorem Calm.round {g : Fn Γ π} {M} (h : Calm K v st z) (plain : ∀ i, Plain v (x i)) (lets : Letting M x z.log) (B : Party Γ.ρ → Listed Γ π → Code₅ π Γ _)
    (e : ∀ i, control₅ i own binds (x i) (runOf st z i).1 (folder st z i) = op₅ .describe >>= B i)
    (P : Party Γ.ρ → Said₅ π Γ → Option (Run π Γ.ρ) × Secrets Γ.ρ → Folder → Stored D → Prop)
    (step : ∀ i bad reg, Sat (low D test (fix g) ⟨bad, i, K.secret i⟩) (B i K.listed) (((runOf st z i).2, store st z i), reg, ())
      fun r w => w.2.1 = reg ∧ P i r.1 (r.2.1, w.1.1) r.2.2 w.1.2) :
    Sat (net (fix g) M) (everyone x st) (z, ()) fun r y => Calm K v r.2 y.1 ∧ ∀ i, P i (r.1 i) (runOf r.2 y.1 i) (folder r.2 y.1 i) (store r.2 y.1 i) :=
  (h.round_via (L := .pure ()) plain lets (fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial) B e (fun i _ y r f s _ => P i y r f s)
    (fun _ _ _ _ _ _ _ _ _ => id) fun i bad reg _ _ => ((step i bad reg).mono fun _ _ c => ⟨c.1, trivial, c.2⟩).via).sat.mono fun _ _ ⟨_, c⟩ => ⟨c.1, c.2.2⟩

end Glaze.Game.Generated.Runs

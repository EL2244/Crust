import Sylvanite.Proof.Math.Passwords.WebRaid.Hall
/-!
The layer `mask` that answers the calls of the hall with `Duo` programs over the calls of `binding`, the game `masked`
that joins them, and the costs of the layer.
-/
open ENNReal
namespace Sylvanite.Pw
open Final Final.Model Harden
open Sylvanite.Comp hiding pure
variable {Leak G G' K St SK α β γ : Type} {RG : G → Type} {RG' : G' → Type} {M : Model Bytes H}

/-- Calls of a game and of parties that the layer plays. -/
abbrev Duo (G : Type) (RG : G → Type) (K St SK : Type) := Comp (G ⊕ Call K St SK) (SumR RG Call.Ans)

namespace Duo
def game (q : G) : Duo G RG K St SK (RG q) := Comp.ask (R := SumR RG Call.Ans) (.inl q)
def own (p : Hon K St SK α) : Duo G RG K St SK α := p.subst fun c => Comp.ask (R := SumR RG Call.Ans) (.inr c)
def acts (p : Duo G RG K St SK α) : Acts G RG K St SK α := p.subst fun
  | .inl q => Prod.fst <$> Acts.game q
  | .inr c => Comp.ask (R := Act.Ans RG) (.own c)
def onto {σ} (h : ∀ q, σ → Hon K St SK (RG q × σ)) : ∀ q : G ⊕ Call K St SK, σ → Hon K St SK (SumR RG Call.Ans q × σ)
  | .inl q, s => h q s
  | .inr c, s => (·, s) <$> Comp.ask c

theorem onto_own {σ} (h : ∀ q, σ → Hon K St SK (RG q × σ)) (p : Hon K St SK α) (s) :
    (own p).sim (onto h) s = (·, s) <$> p := by
  induction p with
  | pure a => rfl
  | query q k ih => exact congrArg (Comp.query _) (funext ih)
  | sample p k ih => exact congrArg (Comp.sample p) (funext ih)
theorem onto_game {σ} (h : ∀ q, σ → Hon K St SK (RG q × σ)) (q s) : (game q).sim (onto h) s = h q s := sim_ask ..

theorem mirror (g : Game G RG β) (p : Duo G RG K St SK α) (s) :
    Mirror Eq (p.sim (onto g.step) s) (p.acts.sim (Act.over g) s) := by
  induction p generalizing s with
  | pure a => exact .pure rfl
  | sample p k ih => exact .sample p fun r _ => ih r s
  | query q k ih =>
    rcases q with q | c
    · simp only [acts, subst_query, sim_query, sim_bind, Pw.over_game, bind_map_left]
      exact (Mirror.of_bis (bis_tally (g.step q s) 0)).bind fun _ _ e => e ▸ ih _ _
    · exact .query c fun r _ => ih r s

def fit : ∀ q : G ⊕ Call K St SK, SumR RG Call.Ans q → Prop | .inl _, _ => True | .inr c, r => c.fit r
abbrev Pays (a : Price) (x : G → ℕ) (p : Duo G RG K St SK α) (n : ℕ) : Prop := SP (Sum.elim x a.of) fit (fun _ => True) p n

theorem costs {a : Price} {x : G → ℕ} {p : Duo G RG K St SK α} {n}
    (h : Pays a x p n) :
    Spa a x (fun _ => True) p.acts n := by
  induction p generalizing n with
  | pure a => trivial
  | sample p k ih => exact fun b e => ih b (h b e)
  | query q k ih => rcases q with q | c <;> exact ⟨h.1, fun r e => ih _ (h.2 _ e)⟩
end Duo

namespace Web
variable [Raid.Channel] (shape : Bytes → Option Shape) (rates : Rate × Rate)

/-- What the layer knows of a call. -/
structure Card where
  (tenant msg kref account : Bytes)
  sets : Bool

/-- The service and the password; the references of the keys; the calls; account and key of each record that opened;
tenant, account and bytes of each record that was made. -/
structure Mask (K St SK : Type) where
  site : Raid.Site K St SK := {}
  refs : List Bytes := []
  jobs : List (Option Card) := []
  opened : List (Bytes × Bytes) := []
  made : List (Bytes × Bytes × Bytes) := []

def krefOf (refs : List Bytes) (c : Cfg) (record : Option Bytes) : Bytes :=
  record.elim (refs[c.key]?.getD []) fun y => ((Record.read.all y).toOption.map (·.kref)).getD []

namespace Mask
variable (w : Mask K St SK)

def opens (x : Duo Rogue Rogue.Ans K St SK (Except Err Bytes)) (c : Cfg) (a : Bytes) (record : Option Bytes) (sets : Bool) :
    Duo Rogue Rogue.Ans K St SK (Except Err Bytes × Mask K St SK) :=
  (fun r => (r, { w with jobs := w.jobs ++ [r.toOption.map (⟨c.tenant, ·, krefOf w.refs c record, a, sets⟩)] })) <$> x

def dud (c : Cfg) : Duo Rogue Rogue.Ans K St SK (Except Err Bytes × Mask K St SK) := w.opens (Duo.game (RG := Rogue.Ans) (.enrol c [] [] [])) c [] none true

def fin (j : ℕ) (x : Card) (resp : Bytes) : Duo Rogue Rogue.Ans K St SK (Except Err Unit × Mask K St SK) :=
  (fun r : Except Err Bytes => (r.map fun _ => (), { w with
    jobs := w.jobs.set j none
    opened := w.opened ++ if x.sets then [] else r.toOption.toList.map (x.account, ·)
    made := w.made ++ if x.sets then r.toOption.toList.map (x.tenant, x.account, ·) else [] })) <$>
    Duo.game (RG := Rogue.Ans) (.finish j resp)

def load (pk kref : Bytes) : Duo Rogue Rogue.Ans K St SK (Bool × Mask K St SK) :=
  (fun ok : Bool => (ok, { w with refs := w.refs ++ if ok then [kref] else [] })) <$> Duo.game (RG := Rogue.Ans) (.load pk kref)

noncomputable def self (q : Raid.Op) : Duo Rogue Rogue.Ans K St SK (q.Ans × Mask K St SK) :=
  Prod.map id ({ w with site := · }) <$> Duo.own (Raid.Site.step shape rates false q w.site)

def enrol (c : Cfg) (a s₀ s₁ : Bytes) : Duo Rogue Rogue.Ans K St SK (Except Err Bytes × Mask K St SK) :=
  match w.site.pw.filter fun _ => s₁.length = 32 with
  | some d => w.opens (Duo.game (RG := Rogue.Ans) (.enrol c a d.2 s₀)) c a none true
  | none => w.dud c

noncomputable def call : ∀ q : Raid.Op, Duo Rogue Rogue.Ans K St SK (q.Ans × Mask K St SK)
  | .key => do
    let some (sk, pk, kref) ← Duo.own (Comp.ask (R := Call.Ans) (.oprf .gen)) | pure (none, w)
    Prod.map (fun _ => some (pk, kref)) id <$> load { w with site.secrets := w.site.secrets ++ [(kref, sk)] } pk kref
  | .load pk kref => w.load pk kref
  | .corrupt i => w.self shape rates (.corrupt i)
  | .draw d => w.self shape rates (.draw d)
  | .send t m n => w.self shape rates (.send t m n)
  | .enrol c a s₀ s₁ => w.enrol c a s₀ s₁
  | .verify c a r => w.site.pw.elim (w.dud c) fun d => w.opens (Duo.game (RG := Rogue.Ans) (.verify c a d.2 r)) c a r false
  | .rekey c i => w.opens (Duo.game (RG := Rogue.Ans) (.rekey c i)) c ((w.opened[i]?.map (·.1)).getD []) none true
  | .again c i guess => w.made[i]?.elim (pure (.error .malformed, w)) fun m =>
    w.site.pw.elim (w.dud { c with tenant := m.1 }) fun d =>
      w.opens (Duo.game (RG := Rogue.Ans) (.verify { c with tenant := m.1 } m.2.1 (guess.getD d.2) (some m.2.2)))
        { c with tenant := m.1 } m.2.1 (some m.2.2) false
  | .deliver j n => w.jobs[j]?.join.elim (pure (.error .malformed, w)) fun x => do
    let (r, w) ← w.self shape rates (.send x.tenant x.msg n)
    match r with
    | .error e => pure (.error e, w)
    | .ok resp => Prod.map (fun r => .ok (resp, r)) id <$> w.fin j x resp
  | .reply j resp => w.jobs[j]?.join.elim (pure (.error .malformed, w)) fun x =>
    if w.site.holds x.kref ∨ (shape x.kref).any Raid.Channel.lets then w.fin j x resp else pure (.error .malformed, w)
  | .steal i => pure (w.made[i]?.map (·.2.2), w)

def truth : Bytes := (w.opened.getLast?.map (·.2)).getD zeros

noncomputable def step : ∀ q : Loud, Mask K St SK → Duo Rogue Rogue.Ans K St SK (q.Ans × Mask K St SK)
  | .call q, w => w.call shape rates q
  | .look _, w => pure (w.truth, w)
  | .keep c a _, w => w.enrol c a (pad w.truth) (pad w.truth)
end Mask

noncomputable def mask : Cast Rogue Rogue.Ans Loud Loud.Ans where
  ω := Mask
  init := {}
  step q w := (w.step shape rates q).acts

/-- The layer over `binding`, as one game. -/
noncomputable def masked (α : Type) : Game Loud Loud.Ans α where
  σ K St SK := Mask K St SK × Shop K St
  init := pure ({}, {})
  step q s := (fun o => (o.1.1, o.1.2, o.2)) <$> (s.1.step shape rates q).sim (Duo.onto (Shop.step shape)) s.2
  tick _ s := s
  judge _ s := (binding shape).judge (SK := Unit) () s.2

noncomputable def masked_plays (α K St SK : Type) :
    (mask shape rates).Plays (masked shape rates α) (binding shape) (fun _ => ()) K St SK where
  R s w t := s = (w, t)
  init := .pure rfl
  step := by
    rintro q _ w t rfl
    have := (Duo.mirror (binding shape) (w.step shape rates q) t).map (f' := id)
      (Ψ := fun o o' => o.1 = o'.1.1 ∧ o.2 = (o'.1.2, o'.2)) (f := fun o => (o.1.1, o.1.2, o.2)) fun _ _ e => e ▸ ⟨rfl, rfl⟩
    rwa [id_map] at this
  tick _ _ := rfl
  judge := by rintro _ _ _ _ rfl; rfl

theorem mask_costs (a : Price) (x : Rogue → ℕ) (y : Loud → ℕ) (u : ℕ) (hx : ∀ q, x q ≤ u)
    (key : a.gen + u ≤ y (.call .key)) (call : ∀ q, a.block * 4 + a.eval * 2 + a.corrupt + u ≤ y (.call q))
    (keep : ∀ c b k, u ≤ y (.keep c b k)) : Nonempty ((mask shape rates).Costs a x y K St SK) := by
  refine ⟨⟨fun _ => True, trivial, fun q w _ => Duo.costs ?_⟩⟩
  have gm {β} (q : Rogue) (f : q.Ans → β) {n} (h : u ≤ n) :
      Duo.Pays a x (f <$> Duo.game (RG := Rogue.Ans) (K := K) (St := St) (SK := SK) q) n := ⟨(hx q).trans h, fun _ _ => trivial⟩
  have ow {β} {p : Hon K St SK β} {n} (h : Sp a (fun _ => True) p n) : Duo.Pays a x (Duo.own (RG := Rogue.Ans) p) n :=
    SP.subst (fun q => SP.ask (w := Sum.elim x a.of) (fit := Duo.fit) (Sum.inr q)) h
  have mp {β γ} {p : Duo Rogue Rogue.Ans K St SK β} {m n} (f : β → γ) (h : Duo.Pays a x p m) (e : m ≤ n) :
      Duo.Pays a x (f <$> p) n := SP.map h (fun _ _ => trivial) e
  have sd (w : Mask K St SK) t m n : Duo.Pays a x (w.self shape rates (.send t m n)) (a.block * 4 + a.eval * 2) :=
    mp _ (ow ((logged_cost (serve_cost shape ..).run _).bind fun _ _ => SP.pure' trivial)) le_rfl
  have en (w : Mask K St SK) c b s₀ s₁ {n} (h : u ≤ n) : Duo.Pays a x (w.enrol c b s₀ s₁) n := by
    unfold Mask.enrol; split <;> exact gm _ _ h
  rcases q with q | k | ⟨c, b, k⟩
  rotate_left
  · trivial
  · exact en w _ _ _ _ (keep ..)
  have h := call q
  have h' : u ≤ y (.call q) := le_of_add_le_right h
  cases q <;> dsimp only [Mask.step, Mask.call]
  case key =>
    refine SP.bind (m := a.gen) (ow (SP.mono (SP.ask _) (fun _ _ => trivial) le_rfl)) (fun r _ => ?_) (le_of_add_le_left key)
    split
    · exact mp _ (gm _ _ (Nat.le_sub_of_add_le' key)) le_rfl
    · trivial
  case load | rekey => exact gm _ _ h'
  case corrupt i =>
    refine mp _ (ow (n := a.corrupt) ?_) (le_of_add_le_right (le_of_add_le_left h))
    simp only [Raid.Site.step]
    cases w.site.secrets[i]?
    exacts [trivial, (SP.ask _).map (fun _ _ => trivial) le_rfl]
  case draw =>
    refine mp _ (ow (n := 0) ?_) (Nat.zero_le _)
    exact .ite (fun _ => trivial) fun _ => (SP.coin _).map fun _ _ => trivial
  case send => exact (sd ..).mono (fun _ _ => trivial) (le_of_add_le_left (le_of_add_le_left h))
  case enrol => exact en w _ _ _ _ h'
  case verify => cases w.site.pw <;> exact gm _ _ h'
  case again _ i _ =>
    cases w.made[i]?
    · trivial
    cases w.site.pw <;> exact gm _ _ h'
  case deliver j _ =>
    cases w.jobs[j]?.join
    · trivial
    refine (sd ..).bind (fun r _ => ?_) (le_of_add_le_left (le_of_add_le_left h))
    rcases r with ⟨_ | _, _⟩
    · trivial
    · exact mp _ (gm _ _ (n := u) le_rfl) (by omega)
  case reply j _ =>
    cases w.jobs[j]?.join
    · trivial
    exact .ite (fun _ => gm _ _ h') fun _ => trivial
  case steal => trivial

end Web
end Sylvanite.Pw

import Ogive.Proof.Pairs.GoodUnique
/-! # What a move must show: witnesses for new calls, deeds for acts on keepers, and the frame -/
noncomputable section
namespace Ogive
open Classical Function Common
namespace Keeper
variable {f : Form} {Γ : Setting} {X Y : Type} {k : Keeper f Γ X Y} {m : Act f Γ X Y}
/-- A list after an act stood before, has a new addition, or is new. -/
theorem lists_from (o : m.Ok k) {d : Hash} {l' : Listed Y} (h : (k.act m).lists d = some l') :
    k.lists d = some l' ∨ (∃ l y, m = .onList d l y ∧ k.lists d = some l ∧ l' = { l with more := y }) ∨ ∃ places, m = .list d places l' := by
  cases m with
  | keep p P => simp only [act, keep] at h; split_ifs at h <;> exact .inl h
  | drop p => exact .inl (Option.filter_eq_some_iff.1 h).1
  | list e places l =>
    simp only [act, setList, update_apply] at h; split_ifs at h with c
    · cases h; cases c; exact .inr (.inr ⟨places, rfl⟩)
    · exact .inl h
  | onList e l y =>
    simp only [act, setList, update_apply] at h; split_ifs at h with c
    · cases h; cases c; exact .inr (.inl ⟨l, y, rfl, o, rfl⟩)
    · exact .inl h
  | shut e => simp only [act, setList, update_apply] at h; split_ifs at h; exact .inl h
  | close e l c => simp only [act, setList, release, update_apply] at h; split_ifs at h; exact .inl h
  | _ => dsimp only [act, setPool, setBlock, setList, release, drop] at h; exact .inl h
/-- A pool after an act stood before, with the same addition unless the act sets it, or is new. -/
theorem pools_from (o : m.Ok k) {pid : Hash} {P' : Pool f Γ X} (h : (k.act m).pools pid = some P') :
    (∃ P, k.pools pid = some P ∧ P.Later P' ∧ (P'.more = P.more ∨ m = .onPool pid P P'.more)) ∨ m = .keep pid P' ∧ pid ∉ k.seen := by
  have key {p : Hash} {P Q : Pool f Γ X} (h : (if pid = p then some Q else k.pools pid) = some P') (e : k.pools p = some P) (l : P.Later Q)
      (u : Q.more = P.more ∨ m = .onPool p P Q.more) : ∃ P, k.pools pid = some P ∧ P.Later P' ∧ (P'.more = P.more ∨ m = .onPool pid P P'.more) := by
    split_ifs at h with c
    · cases h; subst c; exact ⟨P, e, l, u⟩
    · exact ⟨P', h, .refl _, .inl rfl⟩
  cases m with
  | keep p P =>
    simp only [act, keep] at h; split_ifs at h with c
    · exact .inl ⟨P', h, .refl _, .inl rfl⟩
    · simp only [update_apply] at h; split_ifs at h with e
      · cases h; cases e; exact .inr ⟨rfl, c⟩
      · exact .inl ⟨P', h, .refl _, .inl rfl⟩
  | advance p P n => simp only [act, setPool, update_apply] at h; exact .inl (key h o.1 ⟨rfl, rfl, rfl, rfl, o.2⟩ (.inl rfl))
  | commit p P a K =>
    simp only [act, setPool, setBlock, update_apply] at h; exact .inl (key h o.1 ⟨rfl, rfl, rfl, rfl, o.2.2.2.trans (Nat.le_add_right ..)⟩ (.inl rfl))
  | onPool p P x => simp only [act, setPool, update_apply] at h; exact .inl (key h o ⟨rfl, rfl, rfl, rfl, le_rfl⟩ (.inr rfl))
  | drop p =>
    simp only [act, drop, update_apply] at h; split_ifs at h
    exact .inl ⟨P', h, .refl _, .inl rfl⟩
  | _ => dsimp only [act, setPool, setBlock, setList, release, drop] at h; exact .inl ⟨P', h, .refl _, .inl rfl⟩
theorem far_act (o : m.Ok k) {x} (h : ¬ k.Ahead x ∧ ¬ k.InBlock x) : ¬ (k.act m).Ahead x ∧ ¬ (k.act m).InBlock x :=
  ⟨fun c => h.1 (ahead_act o c), fun c => (inBlock_act o c).elim h.2 fun c => h.1 c.1⟩
/-- One keeper moves, and the others stay. -/
theorem acts_update {A : Γ.Party → Keeper f Γ X Y → Act f Γ X Y → Prop} {K : Γ.Party → Keeper f Γ X Y} {i : Γ.Party} {k' : Keeper f Γ X Y}
    (h : Acts (A i) (K i) k') (j : Γ.Party) : Acts (A j) (K j) (update K i k' j) := by
  rw [update_apply]; split_ifs with c
  exacts [c ▸ h, .refl]
end Keeper
namespace Pairs.Sym
open Finset Common.Hop Keeper
open Ogive.Front (Shadow AllListed)
open Ogive.Pairs.Front (InB Hid)
variable {slots : Bool} {Γ : Setting} (a : Rho × Mat) (s rest : Pair) (g : Table slots Γ) (v : Vals slots Γ) (ℓ ℓ' : Trace slots Γ)
  (σ σ' : State slots Γ) (t t' : Shadow (.pairs slots) Γ)
abbrev Act (slots : Bool) (Γ : Setting) := Keeper.Act (.pairs slots) Γ Pairs.Links (After slots Γ)

/-- What a new call must come with, on the last trace, state and shadow. -/
def Witness : Op slots Γ → Prop
  | .mark (.seat pid S) => Pooled g ℓ pid S
  | .mark (.took i pid δ) => pid ∈ (σ.keepers i).seen ∧ ∀ P, (σ.keepers i).pools pid = some P →
      ∃ x, P.more.string = some x ∧ δ = x + (Look.string pid P.S (mateOf P.p)).view a.2 s v
  | .mark (.token i label pid b K) => Heard ℓ (.token pid b K i) ∧ g (onH (.token pid b K i)) = label
  | .make (.com pid S p b K) => (Proper ℓ g (.com pid S p b K) ∧ 1 ≤ K ∧ ∀ j < b + K, (σ.keepers (S p)).Past pid j) ∧
      ∀ b' K', .make (.com pid S p b' K') ∈ ℓ → b = b' ∧ K = K' ∨ b + K ≤ b' ∨ b' + K' ≤ b
  | .mark (.opens i l pid b K ct) => (σ.keepers i).Left (pid, b) ∧ (i, ct) ∈ t.opens ∧ block pid b K ⊆ σ.attempts ∧
      ∃ S p cm sum, S p = i ∧ l = S (partner p) ∧ Content g ℓ pid S b K cm sum ct ∧ cm p = (v (.com pid S p b K)).1 ∧ Sent a s v ℓ t pid S p b K
  | .unlock l => ∀ pid S p b K, .com pid S p b K ∈ l → Done g v ℓ t pid S b K
  | .mark (.summed pid j _) => ∃ S b K ct, Pooled g ℓ pid S ∧ Both ℓ pid S b K ct ∧ b ≤ j ∧ j < b + K
  | .mark (.listed i d₁) => ∃ r, ⟨i, d₁, r⟩ ∈ σ.log
  | .mark (.home d pid S) => ∃ d₁ r l, r.pid = pid ∧ r.S = S ∧ (d = d₁ ∧ Listing a s rest g ℓ d₁ r l ∨ ∃ coin, Coined a s rest g ℓ d d₁ r l coin)
  | .mark (.opened d₁) | .mark (.known d₁ _) => (σ.live d₁).isSome
  | .make (.shf pid S d₁ κ k) => (σ.live d₁).isSome ∧ ¬ Shut ℓ (.shf pid S d₁ κ k)
  | .mark (.placed pid j _ mu _ _) => ∃ d₁ r l lv k, σ.live d₁ = some lv ∧ Listing a s rest g ℓ d₁ r l ∧ AllListed σ.log r.S d₁ ∧
      k < lv.length ∧ r.places[k]? = some (pid, j) ∧ mu = muOf a s rest g r.msg
  | .mark (.side d b) => ∃ d₁ r l coin, Coined a s rest g ℓ d d₁ r l coin ∧ b = decide (coin (hidden Γ + 1) = pieceA g d₁ r)
  | .mark (.bit d k b) => ∃ d₁ r l coin y, Coined a s rest g ℓ d d₁ r l coin ∧ pickAt a s rest g d₁ r l coin k = some y ∧ b = flagA a rest g r y
  | .mark (.link ch d k) => ∃ d₁ r l coin, Coined a s rest g ℓ d d₁ r l coin ∧ (pickAt a s rest g d₁ r l coin k).isSome ∧
      Links g ℓ d (picked a s rest g d₁ r l coin 0 k) ch
  | .mark (.step d e k) => ∃ d₁ r l coin, Coined a s rest g ℓ d d₁ r l coin ∧ (pickAt a s rest g d₁ r l coin k).isSome ∧ At a s rest g d₁ r l coin e k
  | .once (.bod _ S d e p _) | .once (.slo _ S d (.inr e) _ p _) => Used g ℓ σ (S p) d fun l _ => ∃ e', l.more.node = some e' ∧ e.size < e'.size
  | .once (.str _ _ (.fill d i _)) => Used g ℓ σ i d fun l c => l.places.length ≤ c.done
  | _ => True
/-- No names yet. -/
def After.Blank (y : After slots Γ) : Prop := y.node = none ∧ (∀ k, y.sym k = none) ∧ ∀ k, y.gone k = none
/-- What an act on the keeper k of the party i must come with, on the last trace, state and shadow. -/
def Deed (i : Γ.Party) (k : Keeper slots Γ) : Act slots Γ → Prop
  | .keep pid P => pid ∉ k.seen → Pooled g ℓ pid P.S ∧ P.S P.p = i ∧ i ≠ Γ.u ∧ P.toss = pid
  | .onPool _ P x => ∀ y, P.more.string = some y → x.string = some y
  | .commit pid P b K => InB i → Sent a s v ℓ t pid P.S P.p b K
  | .open x K cm sum ct => ∀ P, k.pools x.1 = some P → Content g ℓ x.1 P.S x.2 K cm sum ct ∧ (InB i → ∃ l, Has ℓ (.opens i l x.1 x.2 K ct))
  | .take _ l => ∀ y ∈ l, (∃ S, Taken g ℓ S y) ∧ (InB i → Ready ℓ t y)
  | .list d places l => (∃ r, ⟨i, d, r⟩ ∈ σ.log ∧ r.places = places ∧ Listing a s rest g ℓ d r l.places ∧ l.pid = r.pid ∧ l.mu = muOf a s rest g r.msg ∧
      l.more.w = r.w ∧ l.more.pid = r.pid ∧ l.more.S = r.S ∧ ∀ P, k.pools l.pid = some P → P.more.string.isSome) ∧ l.more.chain = none ∧ l.more.Blank
  | .onList d l y => (y.w = l.more.w ∧ y.pid = l.more.pid ∧ y.S = l.more.S) ∧ (y.chain = none ∨ ¬ InB i → y.Blank) ∧
      (∀ c r, y.chain = some c → ⟨i, d, r⟩ ∈ σ.log → Coined a s rest g ℓ c.d d r l.places c.coin ∧ Has ℓ (.home c.d r.pid r.S) ∧
        (¬ InB i → c.coin (hidden Γ + 1) = pieceA g d r) ∧
        (InB i → ∃ lv, σ.live d = some lv ∧ Chained a s rest g v ℓ d r l.places lv c.done c y.node y.sym y.gone)) ∧
      ∀ c, l.more.chain = some c → ∃ c', y.chain = some c' ∧ c'.d = c.d ∧ c.done ≤ c'.done ∧ ∀ e, l.more.node = some e → ∃ e', y.node = some e' ∧ e.size ≤ e'.size
  | .close d _ c => 1 ≤ c ∧ (InB i → Behind σ d c)
  | .advance .. | .drop _ | .clear _ | .shut _ => True
/-- The new entry of a List that answered. -/
def Entered (e : Entry (.pairs slots) Γ) : Prop := e.i ≠ Γ.u ∧ (∃ p, e.r.S p = e.i) ∧ Has ℓ' (.listed e.i e.d₁) ∧ Has ℓ' (.home e.d₁ e.r.pid e.r.S) ∧
  (∃ l, Listing a s rest g ℓ' e.d₁ e.r l ∧ (InB e.i → ∀ x ∈ l, Ready ℓ' t' x)) ∧
  (∃ l, (Keeper.Act.list e.d₁ e.r.places l).Ok (σ.keepers e.i) ∧ σ'.keepers e.i = (σ.keepers e.i).act (.list e.d₁ e.r.places l)) ∧
  ∀ e' ∈ σ'.log, σ'.live e'.d₁ = none → ¬ AllListed σ'.log e'.r.S e'.d₁
/-- A move from (ℓ, σ, t) to (ℓ', σ', t'). -/
structure Frame : Prop where
  sub : ℓ ⊆ ℓ'
  new : ∀ x ∈ ℓ', x ∈ ℓ ∨ Witness a s rest g v ℓ' σ' t' x
  acts : ∀ i, Acts (Deed a s rest g v ℓ' σ' t' i) (σ.keepers i) (σ'.keepers i)
  runs : ∀ x, some x ∈ σ'.runs → some x ∈ σ.runs ∨ Seated _ x.S ∧ x.S x.p ≠ Γ.u
  attempts : σ.attempts ⊆ σ'.attempts
  sent : ∀ pid S p b K, .make (.com pid S p b K) ∈ ℓ → t'.sent (S p, pid, b) = t.sent (S p, pid, b)
  opens : t.opens ⊆ t'.opens
  shadow : ∀ i ct, (i, ct) ∈ t'.opens → (i, ct) ∈ t.opens ∨ ∃ l pid b K, Has ℓ' (.opens i l pid b K ct)
  ready : t.ready ⊆ t'.ready
  count : t'.tosses = t.tosses ∨ ∃ D : Finset (Hash × ℕ), t'.tosses = #D ∧ D ⊆ σ'.attempts ∧ ∀ x ∈ D, ∃ w, Has ℓ' (.summed x.1 x.2 w)
  log : σ'.log = σ.log ∨ ∃ e, σ'.log = e :: σ.log ∧ Entered a s rest g ℓ' σ σ' t' e
  live : ∀ d lv, σ.live d = some lv → σ'.live d = some lv
  opened : ∀ d₁ lv, σ'.live d₁ = some lv → σ.live d₁ = some lv ∨ Has ℓ' (.opened d₁) ∧ ∃ r l, Listing a s rest g ℓ' d₁ r l ∧ AllListed σ'.log r.S d₁ ∧
    Lives a s rest g v d₁ r l lv ∧ ∀ k < lv.length, ∀ x, l[k]? = some x → Has ℓ' (.placed x.pid x.j x.w (muOf a s rest g r.msg)
      ((pickAt a s rest g d₁ r l (trueCoin g v d₁ r) k).map (·.2.c)) (lv.getD k false))
variable {a s rest g v ℓ ℓ' σ σ' t t'}
theorem Frame.logs (h : Frame a s rest g v ℓ ℓ' σ σ' t t') : σ.log ⊆ σ'.log := by
  rcases h.log with e | ⟨_, e, -⟩ <;> rewrite [e]
  exacts [List.Subset.refl _, List.subset_cons_self _ _]
theorem Deed.usual {i k m} (h : Deed a s rest g v ℓ σ t i k m) : Usual k m := fun _ _ _ e => by subst e; exact h.1
/-- A move of one keeper that leaves runs, log and live lists, and all fields of the shadow but its table, as they are. -/
theorem Frame.keeper {i k'} (sub : ℓ ⊆ ℓ') (acts : Acts (Deed a s rest g v ℓ' { σ with keepers := update σ.keepers i k' } t' i) (σ.keepers i) k')
    (new : ∀ x ∈ ℓ', x ∈ ℓ ∨ Witness a s rest g v ℓ' { σ with keepers := update σ.keepers i k' } t' x)
    (sent : t'.sent = t.sent) (opens : t'.opens = t.opens) (ready : t'.ready = t.ready) (count : t'.tosses = t.tosses) :
    Frame a s rest g v ℓ ℓ' σ { σ with keepers := update σ.keepers i k' } t t' :=
  ⟨sub, new, acts_update (A := Deed a s rest g v ℓ' _ t') acts, fun _ => .inl, Finset.Subset.refl _, fun _ _ _ _ _ _ => by rw [sent], opens ▸ List.Subset.refl _,
    fun _ _ m => .inl (opens ▸ m), ready ▸ List.Subset.refl _, .inl count, .inl rfl, fun _ _ => id, fun _ _ => .inl⟩
/-- Public calls need no witness. -/
theorem new_pub {l : List (Ora slots Γ)} : ∀ x ∈ l.map .pub ++ ℓ, x ∈ ℓ ∨ Witness a s rest g v ℓ' σ t x := fun x m => by
  rcases List.mem_append.1 m with m | m
  · obtain ⟨z, -, rfl⟩ := List.mem_map.1 m; exact .inr trivial
  · exact .inl m
theorem Tabled.grow {l : List (Ora slots Γ)} (h : Tabled g ℓ t) (e : ∀ z, t'.table z = if .inr z ∈ l then some (g (.inr z)) else t.table z)
    (m : ∀ z, .pub (.inr z) ∈ ℓ' ↔ .inr z ∈ l ∨ .pub (.inr z) ∈ ℓ) : Tabled g ℓ' t' := fun z => by
  rw [e, h z]; by_cases c : Sum.inr z ∈ l <;> simp [m, c]
end Pairs.Sym
end Ogive

import Ogive.Proof.Pairs.KeepListPlace
import Common.Tools.Ring
/-! # What a List that answers finds, and the frame that it leaves -/
noncomputable section
namespace Ogive.Pairs.Sym.ListStep
open Classical Function Common Common.Hop Keeper
open Ogive.Front (Shadow AllListed)
open Ogive.Pairs.Front (InB Hid)
variable {slots : Bool} {Γ : Setting} {a : Rho × Mat} {s rest : Pair} {g : Table slots Γ} {v : Vals slots Γ} {ℓ ℓ₁ ℓ' : Trace slots Γ}
  {t t' : Shadow (.pairs slots) Γ} {σ : State slots Γ} {i : Γ.Party} {r : Ask (.pairs slots) Γ} {P : Pool slots Γ} {l : List Attempt} {d₁ : Hash}
theorem asked_optionBind {Z α β : Type} {V : Z → Type} (G : (z : Z) → V z) (p : OptionT (Prog Z V) α) (f : α → OptionT (Prog Z V) β) :
    asked G (p >>= f).run = ((eval G p.run).elim [] fun a => asked G (f a).run) ++ asked G p.run := by
  refine (asked_bind G p.run _).trans (congrArg (· ++ _) ?_)
  cases eval G p.run <;> rfl
theorem asked_up {α : Type} (p : Pairs.Code slots Γ α) : asked g (up p).run = asked g p := asked_bind g p _
theorem list_asked {Y : Type} {k : Ogive.Keeper (.pairs slots) Γ Pairs.Links Y} {pk ready start} (h : Admits k r ready P l) :
    .inl (take 64 (g (.inl pk.encode)) ++ r.msg) ∈ asked g (Ogive.list pk k r ready start).run ∧
    onH (.list r.pid r.S r.approvers r.w (eval g (digest fips pk r.msg)) (l.map fun x => (x.j, x.ct))) ∈ asked g (Ogive.list pk k r ready start).run := by
  have tail {α β : Type} {p : Pairs.Step slots Γ α} {f : α → Pairs.Step slots Γ β} {x z} (e : eval g p.run = some x) (m : z ∈ asked g (f x).run) :
      z ∈ asked g (p >>= f).run := by rw [asked_optionBind, e]; exact List.mem_append_left _ m
  have head {α β : Type} {p : Pairs.Code slots Γ α} {f : α → Pairs.Step slots Γ β} {z} (m : z ∈ asked g p) : z ∈ asked g (up p >>= f).run := by
    rw [asked_optionBind, asked_up]; exact List.mem_append_right _ m
  rw [h.2.1.2.2.1]
  refine ⟨tail h.1 <| tail (if_pos h.2.1) <| tail h.2.2.1 <| tail (if_pos h.2.2.2) <| head (by simp [digest, fips]),
    tail h.1 <| tail (if_pos h.2.1) <| tail h.2.2.1 <| tail (if_pos h.2.2.2) <| tail (eval_up g _) <| head (List.mem_singleton_self _)⟩
theorem vector_pieces : vector a.2 (piecesOf Γ s rest) = sumOf a s rest := by
  rw [vector, sumOf, ← image_add, Fin.sum_univ_two, piecesOf]
  unfold hidden; split_ifs <;> simp [add_comm]

/-- The request passes the tests at the party i and has the name d₁. -/
structure Finds (a : Rho × Mat) (s rest : Pair) (g : Table slots Γ) (ℓ₁ : Trace slots Γ) (σ : State slots Γ) (i : Γ.Party) (r : Ask (.pairs slots) Γ)
    (P : Pool slots Γ) (l : List Attempt) (d₁ : Hash) : Prop where
  (admits : Admits (σ.keepers i) r (·.string.isSome) P l) (none : (σ.keepers i).lists d₁ = none) (listing : Listing a s rest g ℓ₁ d₁ r l)
theorem listing_of (I : Inv a s rest g v ℓ σ t) (c : Clean ℓ₁ g v) (e : ℓ ⊆ ℓ₁) (h : Admits (σ.keepers i) r (·.string.isSome) P l)
    (m : .pub (.inl (take 64 (g (.inl (keyOf a s rest).encode)) ++ r.msg)) ∈ ℓ₁)
    (m' : Heard ℓ₁ (.list r.pid r.S r.approvers r.w (muOf a s rest g r.msg) (l.map fun x => (x.j, x.ct)))) :
    Listing a s rest g ℓ₁ (nameOf g (keyOf a s rest) r l) r l := by
  have keys := list_keys (I.pools.sound i) h.2.2.1
  have len : l.length = r.places.length := by rw [← keys, List.length_map]
  refine ⟨h.2.1.2.2.1 ▸ (I.pools.pool _ _ _ h.1).1.mono e, keys, h.2.2.2.1, ⟨len ▸ h.2.1.1, len ▸ h.2.1.2.1⟩, h.2.1.2.2.2.2.2.1, fun x mx => ?_, m, m', rfl⟩
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 mx
  have pl : r.places[n]? = some x.key := by rw [← keys, List.getElem?_map, hn]; rfl
  obtain ⟨y, my, fy⟩ : ∃ y, l[n]? = some y ∧ (σ.keepers i).free x.key = some y := by
    obtain ⟨lt, q⟩ := List.getElem?_eq_some_iff.1 pl
    exact ⟨_, List.getElem?_eq_getElem (len ▸ lt), q ▸ (List.forall₂_iff_get.1 (forall₂_of_mapM h.2.2.1)).2 n lt (len ▸ lt)⟩
  obtain rfl : x = y := Option.some.inj (hn.symm.trans my)
  obtain ⟨⟨S, k⟩, -⟩ := (I.blocks.records i).1 _ _ fy
  obtain ⟨P', p', q⟩ := h.2.2.2.2 _ (List.mem_of_getElem? pl)
  obtain rfl : S = r.S := ((k.pooled.mono e).unique c ((I.pools.pool _ _ _ p').1.mono e)).trans (q.trans h.2.1.2.2.1.symm)
  exact k.mono e
namespace Finds
variable (F : Finds a s rest g ℓ₁ σ i r P l d₁) (I : Inv a s rest g v ℓ σ t) (c : Clean ℓ₁ g v) (e : ℓ ⊆ ℓ₁)
include F
theorem ok (y) : (Keeper.Act.list d₁ r.places ⟨r.pid, muOf a s rest g r.msg, l, y⟩).Ok (σ.keepers i) :=
  ⟨F.none, F.admits.2.2.1, F.admits.2.2.2.1, F.admits.2.1.1, F.admits.2.1.2.1, by rw [F.admits.1]; rfl⟩
theorem set : r.S = P.S := F.admits.2.1.2.2.1
theorem free {x} (m : x ∈ r.places) : ∃ y ∈ l, (σ.keepers i).free x = some y := list_free (F.ok (After.mk 0 .none 0 r.S .none (fun _ => .none) fun _ => .none)) m
include I
theorem seat : r.S P.p = i ∧ i ≠ Γ.u := F.set ▸ ⟨(I.pools.pool _ _ _ F.admits.1).2.1, (I.pools.pool _ _ _ F.admits.1).2.2.1⟩
theorem ready (b : InB i) : ∀ x ∈ l, Ready ℓ t x := fun x m => by
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 m
  obtain ⟨y, my, fy⟩ := F.free (List.mem_of_getElem? (F.listing.place hn))
  obtain ⟨n', hn'⟩ := List.mem_iff_getElem?.1 my
  have := F.listing.index (F.listing.place hn) (((I.pools.sound i).free _ _ fy).1 ▸ F.listing.place hn')
  subst this
  obtain rfl : x = y := Option.some.inj (hn.symm.trans hn')
  exact ((I.blocks.records i).1 _ _ fy).2 b
include c e
theorem fresh (x) (m : x ∈ σ.log) (h : x.i = i) : x.d₁ ≠ d₁ := fun h' => by
  cases x; cases h; cases h'
  exact I.lists.not_free I.pools c e m F.listing fun x m => let ⟨_, _, q⟩ := F.free m; by rw [q]; rfl
theorem quiet : σ.live d₁ = .none := Option.eq_none_iff_forall_ne_some.2 fun lv h => by
  obtain ⟨-, r', l', k, all, -⟩ := I.lists.live _ _ h
  obtain ⟨rfl, -⟩ := (k.mono e).unique c F.listing
  obtain ⟨x, m, h₁, h₂⟩ := all P.p ((F.seat I).1 ▸ (F.seat I).2)
  exact F.fresh I c e x m (h₁.trans (F.seat I).1) h₂
theorem secret (c₀ : Sound ℓ) : Secret ℓ r.S d₁ := by
  have q := I.lists.quiet _ (F.quiet I c e)
  refine ⟨fun u m pid S κ k n => ?_, q.1, P.p, (F.seat I).1 ▸ (F.seat I).2, fun m => ?_⟩
  · exact q.2.1 pid S κ k (c₀.made_of_unlock m n).2
  · obtain ⟨r', m⟩ := I.lists.listed _ _ m
    exact F.fresh I c e _ m (F.seat I).1 rfl
variable (all : AllListed (⟨i, d₁, r⟩ :: σ.log) r.S d₁)
include all
/-- A party of B has the list in its log, or it is the party that lists now. -/
theorem party : r.S (inB Γ 0) = i ∨ (⟨r.S (inB Γ 0), d₁, r⟩ : Entry _ Γ) ∈ σ.log := by
  obtain ⟨x, m, h₁, h₂⟩ := all (inB Γ 0) (InB.ne_u (seated_inB_B F.listing.pool.1 0))
  refine (List.mem_cons.1 m).imp (fun q => by subst q; exact h₁.symm) fun m => ?_
  obtain ⟨-, -, -, -, ⟨l', k, -⟩, -⟩ := I.lists.entry _ m
  have q : x.r = r := ((k.mono e).unique c (h₂ ▸ F.listing)).1
  rw [← h₁, ← h₂, ← q]; exact m
theorem ready_all : ∀ x ∈ l, Ready ℓ t x := by
  have b := seated_inB_B F.listing.pool.1 0
  rcases F.party I c e all with h | m
  · exact F.ready I (h ▸ b)
  · obtain ⟨-, -, -, -, ⟨l', k, q⟩, -⟩ := I.lists.entry _ m
    exact ((k.mono e).unique c F.listing).2 ▸ q b
/-- No attempt of the list has had a live place. -/
theorem unplaced {k : ℕ} {pid j} (p : r.places[k]? = some (pid, j)) (w mu x b) : ¬ Has ℓ (.placed pid j w mu x b) := fun m => by
  obtain ⟨d', r', l', lv, k', h₁, h₂, h₃, h₄, h₅, -⟩ := I.lists.placed _ _ _ _ _ _ m
  have ne : d₁ ≠ d' := fun q => by rw [← q, F.quiet I c e] at h₁; cases h₁
  have own {d r l} {n : ℕ} (h : Listing a s rest g ℓ₁ d r l) (p : r.places[n]? = some (pid, j)) : Pooled g ℓ₁ pid r.S := by
    rw [← h.keys, List.getElem?_map, Option.map_eq_some_iff] at p
    obtain ⟨y, my, q⟩ := p
    cases q; exact (h.taken y (List.mem_of_getElem? my)).pooled
  have set : r'.S = r.S := (own (h₂.mono e) h₅).unique c (own F.listing p)
  have b := seated_inB_B F.listing.pool.1 0
  obtain ⟨y, my, y₁, y₂⟩ := h₃ (inB Γ 0) (set ▸ InB.ne_u b)
  obtain ⟨-, -, -, -, ⟨l'', k'', -⟩, -⟩ := I.lists.entry _ my
  have ry : y.r = r' := ((k''.mono e).unique c (y₂ ▸ h₂.mono e)).1
  have no : ¬ Behind σ y.d₁ k' := fun ⟨lv', z, q⟩ => by rw [y₂, h₁] at z; cases z; omega
  rw [set] at y₁
  rcases F.party I c e all with h | m'
  · obtain ⟨_, -, q⟩ := F.free (List.mem_of_getElem? p)
    exact no (I.lists.free y my (y₁ ▸ b) k' _ (ry ▸ h₅) (by rw [y₁, h, q]; rfl))
  · refine (I.lists.pair y my _ m' (y₁ ▸ b) y₁ (y₂ ▸ ne.symm) k' k _ (ry ▸ h₅) p).elim no fun ⟨lv', z, _⟩ => ?_
    rw [F.quiet I c e] at z; cases z
end Finds

variable (a s rest g v i r P l d₁) in
/-- The calls of a List that answers, where live is what the opening gives. -/
def Listy (live : Option (List Bool)) : Op slots Γ → Prop
  | .pub _ | .check _ | .get _ | .look _ => True
  | .mark (.seat pid S) => S = r.S ∧ (pid = r.pid ∨ ∃ x ∈ l, x.pid = pid)
  | .mark (.home d pid S) => d = d₁ ∧ pid = r.pid ∧ S = r.S
  | .mark (.listed j d) => j = i ∧ d = d₁
  | .mark (.took j pid δ) => j = i ∧ pid = r.pid ∧ δ = P.more.string.getD 0 + (Look.string r.pid P.S (mateOf P.p)).view a.2 s v
  | .mark (.opened d) | .mark (.known d _) => d = d₁ ∧ live.isSome
  | .make h => ∃ lv k, live = some lv ∧ k < lv.length ∧ h = .shf r.pid r.S d₁ (pieceA g d₁ r) k
  | .mark (.placed pid j _ mu _ _) => mu = muOf a s rest g r.msg ∧ ∃ lv k, live = some lv ∧ k < lv.length ∧ r.places[k]? = some (pid, j)
  | .unlock u => ∀ h ∈ u, ∃ k, h = .shf r.pid r.S d₁ (pieceA g d₁ r) k
  | _ => False
variable (a s rest g v σ i r l d₁) in
/-- What the opening leaves. -/
def Opening (ℓ' : Trace slots Γ) : Option (List Bool) → Prop
  | none => ¬ AllListed (⟨i, d₁, r⟩ :: σ.log) r.S d₁
  | some lv => AllListed (⟨i, d₁, r⟩ :: σ.log) r.S d₁ ∧ Has ℓ' (.opened d₁) ∧ Lives a s rest g v d₁ r l lv ∧
      .unlock ((List.range lv.length).map (.shf r.pid r.S d₁ (pieceA g d₁ r))) ∈ ℓ' ∧ ∀ k < lv.length, ∀ x, l[k]? = some x →
        Has ℓ' (.placed x.pid x.j x.w (muOf a s rest g r.msg) ((pickAt a s rest g d₁ r l (trueCoin g v d₁ r) k).map (·.2.c)) (lv.getD k false))
theorem Opening.mono {live} (h : Opening a s rest g v σ i r l d₁ ℓ₁ live) (e : ℓ₁ ⊆ ℓ') : Opening a s rest g v σ i r l d₁ ℓ' live := by
  cases live with
  | none => exact h
  | some lv => exact ⟨h.1, e h.2.1, h.2.2.1, e h.2.2.2.1, fun k i x m => e (h.2.2.2.2 k i x m)⟩
variable (a s rest g σ i r l d₁) in
abbrev next (live : Option (List Bool)) : State slots Γ := { σ with
  keepers := update σ.keepers i ((σ.keepers i).listed r d₁ (muOf a s rest g r.msg) l ⟨r.w, none, r.pid, r.S, none, fun _ => none, fun _ => none⟩)
  log := ⟨i, d₁, r⟩ :: σ.log, live := update σ.live d₁ live }
theorem frame_list {live} (F : Finds a s rest g ℓ' σ i r P l d₁) (I : Inv a s rest g v ℓ σ t) (c : Clean ℓ' g v)
    (e : Ext (Listy a s rest g v i r P l d₁ live) ℓ ℓ' t t') (o : Opening a s rest g v σ i r l d₁ ℓ' live) (listed : Has ℓ' (.listed i d₁))
    (home : Has ℓ' (.home d₁ r.pid r.S)) : Frame a s rest g v ℓ ℓ' σ (next a s rest g σ i r l d₁ live) t t' := by
  have q := F.quiet I c e.sub
  have lv' : (next a s rest g σ i r l d₁ live).live d₁ = live := by simp only [update_self]
  have off {d} (n : d ≠ d₁) : (next a s rest g σ i r l d₁ live).live d = σ.live d := by simp only [update_of_ne n]
  let y₀ : After slots Γ := ⟨r.w, none, r.pid, r.S, none, fun _ => none, fun _ => none⟩
  have ka : (σ.keepers i).listed r d₁ (muOf a s rest g r.msg) l y₀ = (σ.keepers i).act (.list d₁ r.places ⟨r.pid, muOf a s rest g r.msg, l, y₀⟩) := by
    simp only [act, Keeper.listed]
  have str : ∃ x, P.more.string = some x := Option.isSome_iff_exists.1 F.admits.2.1.2.2.2.2.2.2
  refine ⟨e.sub, fun x m => (e.new x m).imp_right fun k => ?_, acts_update (A := Deed a s rest g v ℓ' _ t') (ka ▸ .one (F.ok y₀) ?_), fun _ => .inl, Finset.Subset.refl _,
    fun _ _ _ _ _ _ => by rw [e.sent], e.opens ▸ List.Subset.refl _, fun _ _ m => .inl (e.opens ▸ m), e.ready ▸ List.Subset.refl _, .inl e.tosses,
    .inr ⟨_, rfl, (F.seat I).2, ⟨P.p, (F.seat I).1⟩, listed, home, ⟨l, F.listing, fun b x m => (F.ready I b x m).mono e.sub (e.ready ▸ List.Subset.refl _)⟩,
      ⟨_, F.ok y₀, by simp only [update_self]; exact ka⟩, fun y m z => ?_⟩, fun d lv h => ?_, fun d lv h => ?_⟩
  · rcases x with _ | h | _ | _ | _ | _ | u | _ | _ | y
    · exact True.intro
    · obtain ⟨lv, n, rfl, lt, rfl⟩ := k
      exact ⟨by rw [lv']; rfl, fun z => z.2 _ o.2.2.2.1 (List.mem_map_of_mem (List.mem_range.2 lt))⟩
    · exact True.intro
    · exact k.elim
    · exact True.intro
    · exact k.elim
    · exact fun pid S p b K m => let ⟨_, z⟩ := k _ m; nomatch z
    · exact k.elim
    · exact True.intro
    cases y <;> try exact k.elim
    · obtain ⟨rfl, rfl | ⟨y, my, rfl⟩⟩ := k
      exacts [F.listing.pool, (F.listing.taken y my).pooled]
    · obtain ⟨rfl, rfl, rfl⟩ := k; exact ⟨_, r, l, rfl, rfl, .inl ⟨rfl, F.listing⟩⟩
    · obtain ⟨rfl, rfl, rfl⟩ := k
      obtain ⟨x, z⟩ := str
      simp only [Witness, update_self, Keeper.listed, Keeper.setList]
      exact ⟨(I.pools.sound _).seen _ _ F.admits.1, fun P' p => by cases F.admits.1.symm.trans p; exact ⟨x, z, by rw [z]; rfl⟩⟩
    · obtain ⟨rfl, rfl⟩ := k; exact ⟨r, List.mem_cons_self⟩
    · rw [Witness, k.1, lv']; exact k.2
    · rw [Witness, k.1, lv']; exact k.2
    · obtain ⟨rfl, lv, n, rfl, lt, p⟩ := k; exact ⟨d₁, r, l, lv, n, lv', F.listing, o.1, lt, p, rfl⟩
  · exact ⟨⟨r, List.mem_cons_self, rfl, F.listing, rfl, rfl, rfl, rfl, rfl, fun P' p => by cases F.admits.1.symm.trans p; exact F.admits.2.1.2.2.2.2.2.2⟩,
      rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  · by_cases n : y.d₁ = d₁
    · have ry : y.r = r := by
        rcases List.mem_cons.1 m with rfl | m
        · rfl
        · obtain ⟨-, -, -, -, ⟨l', k, -⟩, -⟩ := I.lists.entry _ m
          exact ((k.mono e.sub).unique c (n ▸ F.listing)).1
      rw [n, lv'] at z; subst z
      rw [n, ry]; exact o
    · have m' : y ∈ σ.log := (List.mem_cons.1 m).resolve_left fun z => n (z ▸ rfl)
      refine fun all => (I.lists.quiet _ ((off n).symm.trans z)).2.2.2 y m' rfl fun p u => ?_
      obtain ⟨x, mx, h₁, h₂⟩ := all p u
      exact ⟨x, (List.mem_cons.1 mx).resolve_left fun z => n (h₂.symm.trans (z ▸ rfl)), h₁, h₂⟩
  · exact (off fun n => by rw [n, q] at h; cases h).trans h
  · by_cases n : d = d₁
    · subst n
      rw [lv'] at h; subst h
      exact .inr ⟨o.2.1, r, l, F.listing, o.1, o.2.2.1, o.2.2.2.2⟩
    · exact .inl ((off n).symm.trans h)
end Ogive.Pairs.Sym.ListStep

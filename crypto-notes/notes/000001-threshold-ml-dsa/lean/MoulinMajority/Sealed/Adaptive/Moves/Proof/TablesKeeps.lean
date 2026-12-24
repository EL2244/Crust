import MoulinMajority.Sealed.Adaptive.Moves.Proof.TablesBase
/-! # The code keeps the rules of the chest, and reads what fits -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Veiled
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Adaptive.Sealed.OnBytes.Thin (opened_pair pair_comm)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup} {α β : Type} {W : Gear G} {s s' s'' : Trunk G} {c : Ghost G} {o : Svc G → Bool}

/-! ## The chest after a call -/
/-- The chest after a new ciphertext y with the secret k and the coins b. -/
def posted (s : Trunk G) (i : Party G) (u : Source) (t : Deal G) (j : Party G) (y : Ct) (k b : Bytes) : Trunk G :=
  if j ∈ s.vault.fallen then { s with sends := ((i, u, t, j), y) :: s.sends, kept := s.kept ++ [((i, j, y), .inr k)] } else { s with
    sends := ((i, u, t, j), y) :: s.sends, kept := s.kept ++ [((i, j, y), .inl s.ring.made.length)], ring.made := s.ring.made ++ [⟨i, j, List.ofFn y, k, b⟩] }
variable (W s) in
def Wished (i : Party G) : (x : Wish G) → x.Ans × Trunk G → Prop
  | .old κ x, r => r.2 = { s with vault := s.vault.noted i x, log := madeOf (.wish i (.old κ x)) r.1 ++ s.log }
  | .context _ ρ ρ', r => r.2 = { s with log := ⟨r.1, ρ, ρ'⟩ :: s.log }
  | .send u t j, r => s.sends.lookup (i, u, t, j) = some r.1 ∧ r.2 = s ∨ ∃ k b, r.2 = posted s i u t j r.1 k b
  | .flow j h .., r => r.2 = s.entered W i j h
  | _, r => r.2 = s
variable (W s) in
def Ends : (x : Svc G) → x.Ans × Trunk G → Prop
  | .fall j, r => if j ∈ s.vault.fallen then r.2 = s else
      ∃ l, (∀ z ∈ l, z.i = j) ∧ r.2 = dropped s j { s.vault with fallen := s.vault.fallen ++ [j], draws := s.vault.draws ++ l }
  | .wish i x, r => if Refused s.vault i x then r.2 = s else Wished W s i x r
  | _, r => r.2 = s
theorem leaves_mono {Q : Type} {R : Q → Type} {P P' : α → Prop} {p : Prog Q R α} (h : Leaves P p) (u : ∀ a, P a → P' a) : Leaves P' p :=
  bind_pure p ▸ leaves_bind (f := pure) h u
theorem leaves_mapM {Q : Type} {R : Q → Type} {P : β → Prop} {f : α → Prog Q R β} (h : ∀ a, Leaves P (f a)) (l : List α) :
    Leaves (fun r => ∀ b ∈ r, P b) (l.mapM f) := by
  induction l with
  | nil => exact fun _ m => nomatch m
  | cons a l ih => rw [List.mapM_cons]; exact leaves_bind (h a) fun _ u => leaves_bind ih fun _ v => List.forall_mem_cons.2 ⟨u, v⟩
variable (W s) in
theorem ends (x : Svc G) : Leaves (Ends W s x) (code W x s) := by
  cases x with
  | ora | side | ask | more => exact leaves_map _ fun _ => rfl
  | pk => exact rfl
  | fall j =>
    rw [code]; split_ifs with f
    · exact (if_pos f).mpr rfl
    refine leaves_bind (P := fun k => ∃ l, (∀ z ∈ l, z.i = j) ∧ k = { s.vault with fallen := s.vault.fallen ++ [j], draws := s.vault.draws ++ l })
      (leaves_bind (leaves_mapM (P := fun z : Drawn G => z.i = j) (fun _ => by exact fun _ _ => rfl) _) fun l u => ⟨l, u, rfl⟩) ?_
    rintro _ ⟨l, u, rfl⟩; exact (if_neg f).mpr ⟨l, u, rfl⟩
  | wish i x =>
    rw [code]; split_ifs with f
    · exact (if_pos f).mpr rfl
    refine leaves_mono (P := Wished W s i x) ?_ fun _ u => (if_neg f).mpr u
    cases x with
    | old | cts | context => exact leaves_map _ fun _ => rfl
    | send u t j =>
      rw [wishing, Chest.send]; cases e : s.sends.lookup (i, u, t, j) with
      | none => exact fun b => .inr ⟨_, List.ofFn b, by dsimp only [posted]; split <;> rfl⟩
      | some y => exact .inl ⟨e, rfl⟩
    | flow | wide => exact leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => rfl

/-! ## What grows -/
theorem Grows.refl (s : Trunk G) : Grows s s := ⟨rfl, rfl, fun _ => id, fun _ => id, List.prefix_refl _, fun _ => id, fun _ => id, fun _ => id⟩
theorem Grows.trans (a : Grows s s') (b : Grows s' s'') : Grows s s'' := ⟨b.keys.trans a.keys, b.seeds.trans a.seeds, fun _ m => b.fallen (a.fallen m),
  fun _ m => b.shown (a.shown m), a.made.trans b.made, fun _ m => b.tried (a.tried m), fun _ m => b.named (a.named m), fun _ m => b.log (a.log m)⟩
variable (W s) in
theorem entered_eq (i j o) : ∃ n t, s.entered W i j o = { s with named := s.named ++ n, ring.tried := s.ring.tried ++ t } :=
  let ⟨n, t, e⟩ := s.enter_eq W i j o; ⟨n, t, by rw [Trunk.entered, e]⟩
variable (W s) in
theorem entered_known {i j h} (k : ∃ z ∈ s.named, (z.i, z.j, z.h) = (i, j, h)) : s.entered W i j (some h) = s := by rw [Trunk.entered, s.enter_known W k]
theorem grows_enter (i j h) : Grows s (s.entered W i j h) := by
  obtain ⟨n, t, e⟩ := entered_eq W s i j h
  rw [e]; exact ⟨rfl, rfl, fun _ => id, fun _ => id, List.prefix_refl _, List.subset_append_left .., List.subset_append_left .., fun _ => id⟩
theorem enter_vault (i j h) : (s.entered W i j h).vault = s.vault := by obtain ⟨n, t, e⟩ := entered_eq W s i j h; rw [e]
theorem ahead_both (x : Svc G) : Grows s (ahead W s x) ∧ (ahead W s x).vault = s.vault := by
  unfold ahead; split
  · split; exacts [⟨.refl s, rfl⟩, ⟨grows_enter .., enter_vault ..⟩]
  · exact ⟨.refl s, rfl⟩
theorem noted_eq (k : Vault G) (i x) : ∃ l, k.noted i x = { k with sources := l ++ k.sources } := by
  cases x <;> first | exact ⟨[_], rfl⟩ | exact ⟨[], rfl⟩
theorem refused_flow {i j h rid out R} : Refused s.vault i (.flow j h rid out R) ↔ i ∈ s.vault.fallen := or_iff_left id
theorem after_of {x : Svc G} {r} (h : Ends W s x r) : After W s x r.2 := by
  have same (e : r.2 = ahead W s x) (f : ∀ j, x = .fall j → j ∈ s.vault.fallen) : After W s x r.2 := by
    have v := (ahead_both (W := W) (s := s) x).2
    rw [e]; exact ⟨.refl _, rfl, fun _ => by rw [v], fun j u i => by rw [v]; exact ⟨.inl, fun w => w.elim id (· ▸ f j u)⟩⟩
  cases x with
  | ora | side | ask | more | pk => exact same h nofun
  | fall j =>
    by_cases f : j ∈ s.vault.fallen
    · exact same ((if_pos f).mp h) fun _ u => by cases u; exact f
    obtain ⟨l, -, e⟩ := (if_neg f).mp h
    rw [e]
    exact ⟨⟨rfl, rfl, List.subset_append_left .., List.subset_append_left .., List.prefix_refl _, fun _ => id, fun _ => id, fun _ => id⟩, rfl, fun u => (u j rfl).elim,
      fun _ u i => by cases u; exact List.mem_append.trans (or_congr_right List.mem_singleton)⟩
  | wish i x =>
    by_cases f : Refused s.vault i x
    · refine same (((if_pos f).mp h).trans ?_) nofun
      cases x with
      | flow => exact (if_pos (refused_flow.1 f)).symm
      | _ => rfl
    replace h := (if_neg f).mp h
    cases x with
    | cts | wide => exact same h nofun
    | flow => exact same (h.trans (if_neg fun u => f (refused_flow.2 u)).symm) nofun
    | old κ x =>
      obtain ⟨l, e⟩ := noted_eq s.vault i x
      rw [show r.2 = _ from h, e]
      exact ⟨⟨rfl, rfl, fun _ => id, fun _ => id, List.prefix_refl _, fun _ => id, fun _ => id, List.subset_append_right ..⟩, rfl, fun _ => rfl, nofun⟩
    | context =>
      rw [show r.2 = _ from h]
      exact ⟨⟨rfl, rfl, fun _ => id, fun _ => id, List.prefix_refl _, fun _ => id, fun _ => id, List.subset_cons_self ..⟩, rfl, fun _ => rfl, nofun⟩
    | send u t j =>
      rcases h with h | ⟨k, b, e⟩
      · exact same h.2 nofun
      rw [e, posted]; split
      exacts [⟨⟨rfl, rfl, fun _ => id, fun _ => id, List.prefix_refl _, fun _ => id, fun _ => id, fun _ => id⟩, rfl, fun _ => rfl, nofun⟩,
        ⟨⟨rfl, rfl, fun _ => id, fun _ => id, List.prefix_append .., fun _ => id, fun _ => id, fun _ => id⟩, rfl, fun _ => rfl, nofun⟩]
theorem stays : Stays := fun _ W s x => ⟨(ahead_both x).1, leaves_mono (ends W s x) fun _ u => (after_of u).toGrows⟩

/-! ## The rules of the chest -/
theorem prefix_get {l l' : List α} (h : l <+: l') {n : ℕ} {a} (e : l[n]? = some a) : l'[n]? = some a := by
  obtain ⟨t, rfl⟩ := h; rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1, e]
theorem Fine.mono {z} (h : Fine s z) (g : Grows s s') : Fine s' z := { h with
  sent := fun u => let ⟨n, y, a, b, d⟩ := h.sent u; ⟨n, y, a, prefix_get g.made b, d⟩
  taken := fun u => (h.taken u).imp (g.tried ·) fun ⟨n, y, a, b⟩ => ⟨n, y, prefix_get g.made a, b⟩
  down := fun u => (h.down u).imp (g.fallen ·) (g.fallen ·)
  bound := ⟨g.log h.bound.1, h.bound.2⟩ }
theorem mem_of_lookup {A B : Type} [BEq A] [LawfulBEq A] {l : List (A × B)} {a b} (h : l.lookup a = some b) : (a, b) ∈ l := by
  obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 h; rw [e]; simp
theorem lookup_left {A B : Type} [BEq A] {l l' : List (A × B)} {a} (h : (l.lookup a).isSome) : ((l ++ l').lookup a).isSome := by
  rw [List.lookup_append]; cases e : l.lookup a with
  | none => rw [e] at h; cases h
  | some => rfl
theorem lookup_last {A B : Type} [BEq A] [LawfulBEq A] {l : List (A × B)} {a b} : ((l ++ [(a, b)]).lookup a).isSome := by
  rw [List.lookup_append]; cases l.lookup a with
  | none => simp
  | some => rfl
theorem Inv.next {x : Svc G} {r} (h : Inv c s) (a : ∀ y ∈ givenBy x r, y.1 ∉ s.vault.fallen → (s.kept.lookup y).isSome)
    (b : ∀ y ∈ usedBy x, y.1 ∉ s.vault.fallen → ∃ z ∈ s.named, (z.i, z.j, z.h) = y) (d : ∀ y ∈ drewBy x, y.1 ∉ s.vault.fallen → y ∈ s.vault.sources)
    (e : ∀ y ∈ Moves.hashed x r, y.1 ∉ s.vault.fallen → y.2 ∈ s.log := by nofun) :
    Inv (Ghost.next o c x r) s := { h with
  given := fun y m => (List.mem_append.1 m).elim (a y) (h.given y)
  used := fun y m => (List.mem_append.1 m).elim (b y) (h.used y)
  drew := fun y m => (List.mem_append.1 m).elim (d y) (h.drew y)
  hashed := fun y m => (List.mem_append.1 m).elim (e y) (h.hashed y) }
theorem hashed_by {i x r y} (m : y ∈ hashed (G := G) (.wish i x) r) : y.1 = i := by
  rcases x with ⟨_, x⟩ | _ | _ | _ | _ | _ <;> try cases m
  · cases x <;> try cases m
    rw [hashed] at m; split at m
    exacts [congrArg Prod.fst (List.mem_singleton.1 m), nomatch m]
  exacts [rfl, nomatch ‹_ ∈ []›]
theorem point_snd (g : Adaptive.OnBytes.Ring G) (k y) : (g.point true k y).2 = y := rfl
theorem under_snd (g : Adaptive.OnBytes.Ring G) (n y) : (g.under true n y).2 = y := by unfold Adaptive.OnBytes.Ring.under; split <;> rfl
theorem Inv.under (h : Inv c s) {n y} (e : s.ring.made[n]? = some y) (a : y.sender ∉ s.vault.fallen) (b : y.host ∉ s.vault.fallen) (x) :
    s.ring.under true n x = (.inr n, x) := if_pos ⟨rfl, fun m => by
      obtain ⟨_, e', u⟩ := (h.shown n).1 m; cases e.symm.trans e'; exact u.elim a b⟩
theorem Inv.enter (h : Inv c s) {i j o} (hi : i ∉ s.vault.fallen) 
    (r : ∀ h' ∈ o, (j ≠ i ∧ (i, j, Handle.from h' i j) ∈ c.given) ∧ (i, h'.1) ∈ c.hashed ∧ {i, j} ⊆ G.members h'.1.old ∪ G.members h'.1.new) : Inv c (s.entered W i j o) := by
  have g : Grows s (s.entered W i j o) := grows_enter ..
  cases o with
  | none => exact h
  | some a =>
  by_cases k : ∃ z ∈ s.named, (z.i, z.j, z.h) = (i, j, a)
  · rwa [entered_known W s k]
  obtain ⟨⟨ne, gi⟩, hm, mem⟩ := r a rfl
  rw [Trunk.entered, Chest.enter, if_neg k] at g ⊢
  refine { h with
    used := fun x m u => let ⟨z, v, w⟩ := h.used x m u; ⟨z, List.mem_append_left _ v, w⟩
    fine := fun z m => (List.mem_append.1 m).elim (fun m => (h.fine z m).mono g) fun m => ?_
    once := fun z m z' m' e => ?_ }
  · obtain rfl := List.mem_singleton.1 m
    refine ⟨ne.symm, ?_, ?_, fun u => ?_, fun u => ?_, fun u => ?_, h.hashed _ hm hi, mem⟩
    · dsimp only; cases (s.kept.lookup (i, j, a.from i j)).getD _
      exacts [under_snd .., rfl]
    · dsimp only; cases s.ring.made.findIdx? _
      exacts [rfl, under_snd ..]
    · have u := of_decide_eq_true u
      obtain ⟨n | k, e⟩ := Option.isSome_iff_exists.1 (h.given _ gi hi)
      · obtain ⟨y, e₁, e₂, e₃, e₄⟩ := h.number _ n (mem_of_lookup e)
        refine ⟨n, y, ?_, e₁, e₂, e₃, e₄⟩
        dsimp only; rw [e, Option.getD_some, Sum.elim_inl, h.under e₁ (e₂ ▸ u.1) (e₃ ▸ u.2)]
      · exact (u.2 (h.secret _ k (mem_of_lookup e))).elim
    · have u := of_decide_eq_true u
      dsimp only
      cases e : s.ring.made.findIdx? fun x => x.host = i ∧ x.ct = List.ofFn (a.from j i) with
      | none => exact .inl (List.mem_append_right _ (.head _))
      | some n =>
        obtain ⟨l, p, -⟩ := List.findIdx?_eq_some_iff_getElem.1 e
        have p := of_decide_eq_true p
        refine .inr ⟨n, _, List.getElem?_eq_getElem l, p.2, fun w => ?_⟩
        rw [Option.elim_some, h.under (List.getElem?_eq_getElem l) (w ▸ u.2) (p.1 ▸ u.1)]
    · exact (not_and_or.1 fun w => u (decide_eq_true w)).imp not_not.1 not_not.1
  · rcases List.mem_append.1 m with m | m <;> rcases List.mem_append.1 m' with m' | m'
    · exact h.once z m z' m' e
    · obtain rfl := List.mem_singleton.1 m'; exact (k ⟨z, m, e⟩).elim
    · obtain rfl := List.mem_singleton.1 m; exact (k ⟨z', m', e.symm⟩).elim
    · rw [List.mem_singleton.1 m, List.mem_singleton.1 m']
theorem Inv.posting (h : Inv c s) {i u t j y k b} (hi : i ∉ s.vault.fallen) :
    Inv c (Veiled.posted s i u t j y k b) ∧ ((Veiled.posted s i u t j y k b).kept.lookup (i, j, y)).isSome := by
  unfold Veiled.posted; split
  · next f =>
    exact ⟨{ h with
      given := fun x m v => lookup_left (h.given x m v)
      posted := List.forall_mem_cons.2 ⟨lookup_last, fun z m => lookup_left (h.posted z m)⟩
      number := fun x n m => h.number x n ((List.mem_append.1 m).resolve_right (by simp))
      secret := fun x k m => (List.mem_append.1 m).elim (h.secret x k) fun m => by cases List.mem_singleton.1 m; exact f
      fine := fun z m => { h.fine z m with } }, lookup_last⟩
  · next f =>
    refine ⟨{ h with
      given := fun x m v => lookup_left (h.given x m v)
      posted := List.forall_mem_cons.2 ⟨lookup_last, fun z m => lookup_left (h.posted z m)⟩
      number := fun x n m => (List.mem_append.1 m).elim (fun m => let ⟨y, e, v⟩ := h.number x n m; ⟨y, prefix_get (List.prefix_append ..) e, v⟩)
        fun m => by
          obtain ⟨rfl, e⟩ := Prod.mk.inj (List.mem_singleton.1 m)
          exact ⟨⟨i, j, List.ofFn y, k, b⟩, by rw [Sum.inl.inj e]; exact List.getElem?_concat_length, rfl, rfl, by dsimp only⟩
      secret := fun x k m => h.secret x k ((List.mem_append.1 m).resolve_right (by simp))
      shown := fun n => (h.shown n).trans ⟨fun ⟨y, e, v⟩ => ⟨y, prefix_get (List.prefix_append ..) e, v⟩, fun ⟨y, e, v⟩ => ⟨y, ?_, v⟩⟩
      fine := fun z m => (h.fine z m).mono ⟨rfl, rfl, fun _ => id, fun _ => id, List.prefix_append .., fun _ => id, fun _ => id, fun _ => id⟩ }, lookup_last⟩
    rcases lt_or_ge n s.ring.made.length with l | l
    · exact (List.getElem?_append_left l).symm.trans e
    · have := List.mem_of_getElem? ((List.getElem?_append_right l).symm.trans e)
      cases List.mem_singleton.1 this; exact (v.elim hi f).elim
theorem Inv.dropping (h : Inv c s) {j l} (u : ∀ z ∈ l, z.i = j) :
    Inv c (dropped s j { s.vault with fallen := s.vault.fallen ++ [j], draws := s.vault.draws ++ l }) := { h with
  down := congrArg (· ++ [j]) h.down
  given := fun x m v => h.given x m fun w => v (List.mem_append_left _ w)
  secret := fun x k m => List.mem_append_left _ (h.secret x k m)
  used := fun x m v => h.used x m fun w => v (List.mem_append_left _ w)
  drew := fun x m v => h.drew x m fun w => v (List.mem_append_left _ w)
  hashed := fun x m v => h.hashed x m fun w => v (List.mem_append_left _ w)
  draws := fun z m => (List.mem_append.1 m).elim (fun m => List.mem_append_left _ (h.draws z m)) fun m => List.mem_append_right _ (List.mem_singleton.2 (u z m))
  shown := fun n => by
    have := h.shown n
    simp only [dropped, List.mem_append, List.mem_filter, List.mem_range, List.mem_singleton, decide_eq_true_eq, Option.mem_def]
    refine ⟨fun w => w.elim (fun w => (this.1 w).imp fun _ w => ⟨w.1, w.2.imp .inl .inl⟩) fun ⟨_, _, y, e, w⟩ => ⟨y, e, w.imp .inr .inr⟩, fun ⟨y, e, w⟩ => ?_⟩
    by_cases m : n ∈ s.ring.shown
    · exact .inl m
    · have no (w : y.sender ∈ s.vault.fallen ∨ y.host ∈ s.vault.fallen) := m (this.2 ⟨y, e, w⟩)
      exact .inr ⟨(List.getElem?_eq_some_iff.1 e).1, m, y, e, w.imp (·.resolve_left fun v => no (.inl v)) (·.resolve_left fun v => no (.inr v))⟩
  fine := fun z m => (h.fine z m).mono ⟨rfl, rfl, List.subset_append_left .., List.subset_append_left .., List.prefix_refl _, fun _ => id, fun _ => id, fun _ => id⟩ }
theorem inv_of {x : Svc G} {r} (ok : c.Rule x) (h : Inv c s) (e : Ends W s x r) : Inv (Ghost.next o c x r.1) r.2 := by
  cases x with
  | ora | side | ask | more | pk => rw [show r.2 = s from e]; exact h.next nofun nofun nofun
  | fall j =>
    by_cases f : j ∈ s.vault.fallen
    · rw [show r.2 = s from (if_pos f).mp e]; exact h.next nofun nofun nofun
    · obtain ⟨l, u, e⟩ := (if_neg f).mp e; rw [e]; exact (h.dropping u).next nofun nofun nofun
  | wish i x =>
    by_cases f : Refused s.vault i x
    · rw [show r.2 = s from (if_pos f).mp e]
      cases x with
      | cts | wide => exact h.next nofun nofun nofun
      | context => exact h.next nofun nofun nofun fun y m v => (f.elim (hashed_by m ▸ v) id).elim
      | flow j a =>
        exact h.next nofun (fun y m u => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; exact (u (refused_flow.1 f)).elim) nofun
      | send u t j =>
        exact h.next (fun y m v => by cases List.mem_singleton.1 m; exact (f.elim v fun w => w (h.drew _ ok.2 v)).elim) nofun nofun
      | old κ x =>
        cases x with
        | nonce u => exact h.next nofun nofun fun y m v => by cases List.mem_singleton.1 m; exact (f.elim v id).elim
        | hash => exact h.next nofun nofun nofun fun y m v => (f.elim (hashed_by m ▸ v) id).elim
        | _ => exact h.next nofun nofun nofun
    have hi : i ∉ s.vault.fallen := fun u => f (.inl u)
    replace e := (if_neg f).mp e
    cases x with
    | cts | wide => rw [show r.2 = s from e]; exact h.next nofun nofun nofun
    | context =>
      rw [show r.2 = _ from e]
      exact Inv.next { h with hashed := fun y m v => .tail _ (h.hashed y m v), fine := fun z m => { h.fine z m with bound := ⟨.tail _ (h.fine z m).bound.1, (h.fine z m).bound.2⟩ } }
        nofun nofun nofun fun y m _ => by cases List.mem_singleton.1 m; exact .head _
    | flow j a =>
      rw [show r.2 = _ from e]
      refine (h.enter hi ok).next nofun (fun y m _ => ?_) nofun
      obtain ⟨b, w, rfl⟩ := List.mem_map.1 m
      rw [show a = some b from Option.mem_toList.1 w]; exact s.enter_has W i j b
    | send u t j =>
      rcases e with ⟨e, e'⟩ | ⟨k, b, e⟩
      · rw [e']; exact h.next (fun y m _ => by cases List.mem_singleton.1 m; exact h.posted _ (mem_of_lookup e)) nofun nofun
      · rw [e]; exact (h.posting hi).1.next (fun y m _ => by cases List.mem_singleton.1 m; exact (h.posting hi).2) nofun nofun
    | old κ x =>
      rw [show r.2 = _ from e]
      cases x with
      | nonce u =>
        exact Inv.next { h with drew := fun y m v => .tail _ (h.drew y m v), fine := fun z m => { h.fine z m with } } nofun nofun
          fun y m _ => by cases List.mem_singleton.1 m; exact .head _
      | hash =>
        exact Inv.next { h with
          hashed := fun y m v => List.mem_append_right _ (h.hashed y m v)
          fine := fun z m => { h.fine z m with bound := ⟨List.mem_append_right _ (h.fine z m).bound.1, (h.fine z m).bound.2⟩ } }
          nofun nofun nofun fun y m _ => List.mem_append_left _ (List.mem_map_of_mem m)
      | _ => exact h.next nofun nofun nofun

/-! ## What the code reads -/
variable {x : Svc G}
theorem only_atom {a : Atom G} (h : Fit s x a) : Only (Fit s x) (atom a) := ⟨h, fun _ => trivial⟩
theorem only_mapM {Q : Type} {R : Q → Type} {P : Q → Prop} {f : α → Prog Q R β} {l : List α} (h : ∀ a ∈ l, Only P (f a)) : Only P (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons a l ih => rw [List.mapM_cons]; exact (h a (.head _)).bind fun _ => (ih fun b m => h b (.tail _ m)).bind fun _ => trivial
theorem spare_some {k : Vault G} {y p} (e : Vault.spare k y = some p) : k.keys.1 p = y ∧ ∃ i ∈ k.fallen, ∃ j, p = pairOf i j := by
  have := List.find?_some e
  obtain ⟨i, m, u⟩ := List.mem_flatMap.1 (List.mem_of_find?_eq_some e)
  obtain ⟨j, -, u⟩ := List.mem_map.1 u
  exact ⟨of_decide_eq_true this, i, m, j, u.symm⟩
theorem pair_opened {F : List (Party G)} {a b : Party G} (h : a ∈ F ∨ b ∈ F) : OnBytes.Opened F (pairOf a b) := by
  unfold pairOf
  rcases le_total a b with u | u <;> simp only [OnBytes.Opened, u, min_eq_left, max_eq_right, min_eq_right, max_eq_left]
  exacts [h, h.symm]
theorem facing_opened {F : List (Party G)} {p} (h : OnBytes.Opened F p) (f n) : (facing f p n).1 ∈ F ∨ (facing f p n).2 ∈ F := by
  unfold facing; split
  exacts [h.symm, h]
theorem spare_opened {k : Vault G} {y p} (e : Vault.spare k y = some p) : OnBytes.Opened k.fallen p :=
  let ⟨_, _, m, _, u⟩ := spare_some e; u ▸ pair_opened (.inl m)
theorem only_owned {p} {u : Use G} (e : ∀ n v w, u = .keyed (.echo n v w) → Echo s.vault.fallen x none (facing (marks none) p n).1 (facing (marks none) p n).2 v w) :
    Only (Fit s x) (owned extra none p u) := by
  rcases u with (_ | _ | _) | _
  exacts [⟨rfl, fun _ => trivial⟩, ⟨⟨rfl, e _ _ _ rfl⟩, fun _ => trivial⟩, ⟨rfl, fun _ => trivial⟩, ⟨rfl, fun _ => trivial⟩]
theorem only_lock (y u) : Only (Fit s x) (lock s.vault y u) := by
  rw [lock]; cases e : Vault.spare s.vault y with
  | none => exact ⟨trivial, fun _ => trivial⟩
  | some p => exact only_owned fun _ _ _ _ => (facing_opened (spare_opened e) ..).imp id .inl
theorem only_pub (y : Spot G) : Only (Fit s x) (pub s.vault y) :=
  ask_both s.vault (rd := cell) (rest := passed s.vault) (rd' := cell) (rest' := passed s.vault) (fun _ p _ => Only (Fit s x) p) y
    (fun c u => by cases c <;> first | exact (u _ rfl).elim | exact ⟨trivial, fun _ => trivial⟩)
    (by cases y <;> first | exact only_lock _ (.keyed _) | exact ⟨trivial, fun _ => trivial⟩)
theorem only_more (h : ∀ z ∈ s.vault.draws, z.i ∈ s.vault.fallen) (y : More G) : Only (Fit s x) (more s.vault y) := by
  cases y with
  | coins y t i j =>
    rw [more]; cases e : s.vault.draws.find? _ with
    | none => exact ⟨trivial, fun _ => trivial⟩
    | some z =>
      dsimp only [Option.elim]; split
      exacts [⟨.inl (h z (List.mem_of_find?_eq_some e)), fun _ => trivial⟩, ⟨trivial, fun _ => trivial⟩]
  | pad y rid n => exact only_lock y (.pad rid n)
  | _ => exact ⟨trivial, fun _ => trivial⟩
theorem only_key {i j a} {u : Use G} (v : s'.vault = s.vault) (n : (s.enter W i j a).named ⊆ s'.named)
    (e : ∀ n w y, u = .keyed (.echo n w y) → Echo s'.vault.fallen x a (facing (marks a) (pairOf i j) n).1 (facing (marks a) (pairOf i j) n).2 w y) :
    Only (Fit s' x) (key W s i j a u) := by
  rw [key]; cases f : s.found W i j a with
  | none =>
    cases a with
    | some a =>
      obtain ⟨z, m, w⟩ := s.enter_has W i j a
      exact (List.find?_eq_none.1 f z m (decide_eq_true w)).elim
    | none => exact only_owned e
  | some z =>
    obtain ⟨b, rfl, f⟩ := Option.bind_eq_some_iff.1 f
    have m := n (List.mem_of_find?_eq_some f)
    have w := List.find?_some f
    replace w := of_decide_eq_true w
    cases w
    dsimp only [Option.elim]; split
    · next k => exact ⟨⟨m, k, e⟩, fun _ => trivial⟩
    · next k => exact (only_atom (a := .value z) ⟨m, k⟩).bind fun y => v ▸ only_lock y u
theorem only_old (h : Inv c s) {i κ} {y : Want G} (hi : i ∉ s.vault.fallen) (r : ∀ j ∈ peers i y, ∀ a ∈ κ j, (i, j, a) ∈ c.used) :
    Only (Fit s (.wish i (.old κ y))) (answering i κ (fun z => atom (.ora z)) (pub s.vault) cell (fun j => shaped (key W s i j (κ j)) (κ j) κ.new) y) := by
  have k (j) (m : j ∈ peers i y) (u : Use G) (e : ∀ n w v, u = .keyed (.echo n w v) →
      Echo s.vault.fallen (.wish i (.old κ y)) (κ j) (facing (marks (κ j)) (pairOf i j) n).1 (facing (marks (κ j)) (pairOf i j) n).2 w v) :
      Only (Fit s (.wish i (.old κ y))) (key W s i j (κ j) u) := by
    refine only_key rfl ?_ e
    cases w : κ j with
    | none => exact fun _ => id
    | some a => rewrite [Chest.enter_known W _ (h.used _ (r j m a w) hi)]; exact fun _ => id
  cases y with
  | ora | nonce | seeds => exact ⟨trivial, fun _ => trivial⟩
  | hash x => exact only_pub (.hash x.raw)
  | pub => exact (only_pub _).map _
  | runKey j rid => exact k j (.head _) (.keyed (.run ..)) nofun
  | tag j v e => exact k j (.head _) (.keyed (.echo ..)) fun _ _ _ w => by cases w; rw [facing_marks]; exact .inr (.inr (.inl ⟨κ, rfl, rfl⟩))
  | check j v e y =>
    exact (k j (.head _) (.keyed (.echo (marks (κ j) κ.new j i) v e)) fun _ _ _ w => by
      cases w; rw [pair_comm, facing_marks]; exact .inr (.inr (.inr ⟨κ, y, rfl, rfl⟩))).map _
  | expects v j => exact (k j (.head _) (.keyed (.mark ..)) nofun).map _
  | due v S => exact (only_mapM fun j m => k j m (.keyed (.mark .view (nums (κ j) κ.new j i) v)) nofun).map _
  | close l v S last m =>
    refine (only_mapM fun j m => k j m (.keyed (.mark l (nums (κ j) κ.new i j) v)) nofun).bind fun _ =>
      (only_mapM fun j m => k j m (.keyed (.mark l (nums (κ j) κ.new j i) v)) nofun).bind fun due => ?_
    cases last
    · exact (only_pub (.cover ..)).bind fun _ => trivial
    · exact (only_mapM fun y _ => only_pub (.markHash v (number κ.new y.1) (number κ.new i) y.2)).bind fun _ => (only_pub (.cover ..)).bind fun _ => trivial
theorem only_code (ok : c.Rule x) (h : Inv c s) : Only (Fit (ahead W s x) x) (code W x s) := by
  cases x with
  | ora | side => exact ⟨trivial, fun _ => trivial⟩
  | ask y => exact (only_pub (s := s) y).map _
  | more y => exact (only_more (s := s) h.draws y).map _
  | pk => trivial
  | fall j =>
    rw [code]; split
    · trivial
    · exact Only.map _ ((only_mapM fun _ _ => by exact ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩).bind fun _ => trivial)
  | wish i y =>
    rw [code]; split
    · trivial
    next f =>
    have hi : i ∉ s.vault.fallen := fun u => f (.inl u)
    cases y with
    | old κ y => exact (only_old h hi ok).map _
    | cts | context => exact ⟨trivial, fun _ => trivial⟩
    | send u t j =>
      rw [wishing, Chest.send]; cases s.sends.lookup (i, u, t, j)
      exacts [((only_atom (a := .extra (.coins i u t j)) (.inr rfl)).map _).map _, trivial]
    | flow j a rid out R =>
      rw [ahead, if_neg hi]
      exact (only_key (u := .keyed (.run ..)) (enter_vault ..) (fun _ => id) nofun).bind fun y => (enter_vault (W := W) (s := s) i j a ▸ only_pub (.streams ..)).bind fun _ =>
        (only_key (u := .pad ..) (enter_vault ..) (fun _ => id) nofun).map _
    | wide => exact ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩⟩
theorem inv_ahead (ok : c.Rule x) (h : Inv c s) : Inv c (ahead W s x) := by
  unfold ahead; split
  · split
    exacts [h, h.enter ‹_› ok]
  · exact h
theorem keeps : Keeps := fun _ W _ _ s x ok h => ⟨(ahead_both x).1, (ahead_both x).2, only_code ok.1 h,
  leaves_mono (ends W s x) fun _ u => ⟨inv_of ok.1 h u, after_of u⟩, (inv_ahead ok.1 h).fine⟩
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Veiled

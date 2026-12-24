import MoulinMajority.Sealed.Adaptive.Keys.Proof.TablesBase
/-! # The code keeps the rules of the chest, and reads what fits -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Keys.Veiled
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Adaptive.Sealed.Thin (ask_both opened_pair pair_comm)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup} {α β : Type} {W : Gear G} {s s' s'' : Chest G} {c : Ghost G} {o : Svc G → Bool}

/-! ## The chest after a call -/
/-- The chest after a new ciphertext y with the secret k and the coins b. -/
def posted (s : Chest G) (i : Party G) (u : Source) (t : Task G) (j : Party G) (y : Ct) (k b : Bytes) : Chest G :=
  if j ∈ s.vault.fallen then { s with sends := ((i, u, t, j), y) :: s.sends, kept := s.kept ++ [((i, j, y), .inr k)] } else { s with
    sends := ((i, u, t, j), y) :: s.sends, kept := s.kept ++ [((i, j, y), .inl s.ring.made.length)], ring.made := s.ring.made ++ [⟨i, j, List.ofFn y, k, b⟩] }
variable (W s) in
def Wished (i : Party G) : (x : Wish G) → x.Ans × Chest G → Prop
  | .old _ x, r => r.2 = { s with vault := s.vault.noted i x }
  | .send u t j, r => s.sends.lookup (i, u, t, j) = some r.1 ∧ r.2 = s ∨ ∃ k b, r.2 = posted s i u t j r.1 k b
  | .flow j h .., r => r.2 = s.enter W i j h
  | _, r => r.2 = s
variable (W s) in
def Ends : (x : Svc G) → x.Ans × Chest G → Prop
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
    | old | cts => exact leaves_map _ fun _ => rfl
    | send u t j =>
      rw [wishing, Chest.send]; cases e : s.sends.lookup (i, u, t, j) with
      | none => exact leaves_map _ fun b => .inr ⟨_, _, rfl⟩
      | some y => exact .inl ⟨e, rfl⟩
    | flow => exact leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => rfl
    | wide => exact leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => rfl

/-! ## What grows -/
theorem Grows.refl (s : Chest G) : Grows s s := ⟨rfl, rfl, fun _ => id, fun _ => id, List.prefix_refl _, fun _ => id, fun _ => id⟩
theorem Grows.trans (a : Grows s s') (b : Grows s' s'') : Grows s s'' := ⟨b.keys.trans a.keys, b.seeds.trans a.seeds, fun _ m => b.fallen (a.fallen m),
  fun _ m => b.shown (a.shown m), a.made.trans b.made, fun _ m => b.tried (a.tried m), fun _ m => b.named (a.named m)⟩
theorem grows_enter (i j h) : Grows s (s.enter W i j h) := by
  obtain ⟨n, t, e⟩ := s.enter_eq W i j h
  rw [e]; exact ⟨rfl, rfl, fun _ => id, fun _ => id, List.prefix_refl _, List.subset_append_left .., List.subset_append_left ..⟩
theorem enter_vault (i j h) : (s.enter W i j h).vault = s.vault := by obtain ⟨n, t, e⟩ := s.enter_eq W i j h; rw [e]
theorem ahead_both (x : Svc G) : Grows s (ahead W s x) ∧ (ahead W s x).vault = s.vault := by
  unfold ahead; split
  · split; exacts [⟨.refl s, rfl⟩, ⟨grows_enter .., enter_vault ..⟩]
  · exact ⟨.refl s, rfl⟩
theorem noted_eq (k : Vault G) (i x) : ∃ l, k.noted i x = { k with sources := l ++ k.sources } := by
  cases x <;> first | exact ⟨[_], rfl⟩ | exact ⟨[], rfl⟩
theorem refused_flow {i j h rid out} : Refused s.vault i (.flow j h rid out) ↔ i ∈ s.vault.fallen := or_iff_left id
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
    exact ⟨⟨rfl, rfl, List.subset_append_left .., List.subset_append_left .., List.prefix_refl _, fun _ => id, fun _ => id⟩, rfl, fun u => (u j rfl).elim,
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
      exact ⟨⟨rfl, rfl, fun _ => id, fun _ => id, List.prefix_refl _, fun _ => id, fun _ => id⟩, rfl, fun _ => rfl, nofun⟩
    | send u t j =>
      rcases h with h | ⟨k, b, e⟩
      · exact same h.2 nofun
      rw [e, posted]; split
      exacts [⟨⟨rfl, rfl, fun _ => id, fun _ => id, List.prefix_refl _, fun _ => id, fun _ => id⟩, rfl, fun _ => rfl, nofun⟩,
        ⟨⟨rfl, rfl, fun _ => id, fun _ => id, List.prefix_append .., fun _ => id, fun _ => id⟩, rfl, fun _ => rfl, nofun⟩]
theorem stays : Stays := fun _ W s x => ⟨(ahead_both x).1, leaves_mono (ends W s x) fun _ u => (after_of u).toGrows⟩

/-! ## The rules of the chest -/
theorem prefix_get {l l' : List α} (h : l <+: l') {n : ℕ} {a} (e : l[n]? = some a) : l'[n]? = some a := by
  obtain ⟨t, rfl⟩ := h; rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1, e]
theorem Fine.mono {z} (h : Fine W s z) (g : Grows s s') : Fine W s' z := { h with
  sent := fun u => let ⟨n, y, a, b, d⟩ := h.sent u; ⟨n, y, a, prefix_get g.made b, d⟩
  taken := fun u => (h.taken u).imp (g.tried ·) fun ⟨n, y, a, b⟩ => ⟨n, y, prefix_get g.made a, b⟩
  down := fun u => (h.down u).imp (g.fallen ·) (g.fallen ·) }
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
theorem Inv.next {x : Svc G} {r} (h : Inv W c s) (a : ∀ y ∈ givenBy x r, y.1 ∉ s.vault.fallen → (s.kept.lookup y).isSome)
    (b : ∀ y ∈ usedBy x, y.1 ∉ s.vault.fallen → ∃ z ∈ s.named, (z.i, z.j, z.h) = y) (d : ∀ y ∈ drewBy x, y.1 ∉ s.vault.fallen → y ∈ s.vault.sources) :
    Inv W (Ghost.next o c x r) s := { h with
  given := fun y m => (List.mem_append.1 m).elim (a y) (h.given y)
  used := fun y m => (List.mem_append.1 m).elim (b y) (h.used y)
  drew := fun y m => (List.mem_append.1 m).elim (d y) (h.drew y) }
theorem point_snd (g : OnBytes.Ring G) (k y) : (g.point true k y).2 = y := rfl
theorem under_snd (g : OnBytes.Ring G) (n y) : (g.under true n y).2 = y := by unfold OnBytes.Ring.under; split <;> rfl
theorem Inv.under (h : Inv W c s) {n y} (e : s.ring.made[n]? = some y) (a : y.sender ∉ s.vault.fallen) (b : y.host ∉ s.vault.fallen) (x) :
    s.ring.under true n x = (.inr n, x) := if_pos ⟨rfl, fun m => by
      obtain ⟨_, e', u⟩ := (h.shown n).1 m; cases e.symm.trans e'; exact u.elim a b⟩
theorem Inv.enter (h : Inv W c s) {i j o} (hi : i ∉ s.vault.fallen) (r : ∀ h' ∈ o, j ≠ i ∧ (i, j, Handle.from h' i j) ∈ c.given) : Inv W c (s.enter W i j o) := by
  have g : Grows s (s.enter W i j o) := grows_enter ..
  cases o with
  | none => exact h
  | some a =>
  by_cases k : ∃ z ∈ s.named, (z.i, z.j, z.h) = (i, j, a)
  · rwa [Chest.enter_known W s k]
  obtain ⟨ne, gi⟩ := r a rfl
  rw [Chest.enter, if_neg k] at g ⊢
  refine { h with
    used := fun x m u => let ⟨z, v, w⟩ := h.used x m u; ⟨z, List.mem_append_left _ v, w⟩
    fine := fun z m => (List.mem_append.1 m).elim (fun m => (h.fine z m).mono g) fun m => ?_
    once := fun z m z' m' e => ?_ }
  · obtain rfl := List.mem_singleton.1 m
    refine ⟨ne.symm, ?_, ?_, fun u => ?_, fun u => ?_, fun u => ?_⟩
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
theorem Inv.posting (h : Inv W c s) {i u t j y k b} (hi : i ∉ s.vault.fallen) :
    Inv W c (Veiled.posted s i u t j y k b) ∧ ((Veiled.posted s i u t j y k b).kept.lookup (i, j, y)).isSome := by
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
      fine := fun z m => (h.fine z m).mono ⟨rfl, rfl, fun _ => id, fun _ => id, List.prefix_append .., fun _ => id, fun _ => id⟩ }, lookup_last⟩
    rcases lt_or_ge n s.ring.made.length with l | l
    · exact (List.getElem?_append_left l).symm.trans e
    · have := List.mem_of_getElem? ((List.getElem?_append_right l).symm.trans e)
      cases List.mem_singleton.1 this; exact (v.elim hi f).elim
theorem Inv.dropping (h : Inv W c s) {j l} (u : ∀ z ∈ l, z.i = j) :
    Inv W c (dropped s j { s.vault with fallen := s.vault.fallen ++ [j], draws := s.vault.draws ++ l }) := { h with
  down := congrArg (· ++ [j]) h.down
  given := fun x m v => h.given x m fun w => v (List.mem_append_left _ w)
  secret := fun x k m => List.mem_append_left _ (h.secret x k m)
  used := fun x m v => h.used x m fun w => v (List.mem_append_left _ w)
  drew := fun x m v => h.drew x m fun w => v (List.mem_append_left _ w)
  draws := fun z m => (List.mem_append.1 m).elim (fun m => List.mem_append_left _ (h.draws z m)) fun m => List.mem_append_right _ (List.mem_singleton.2 (u z m))
  shown := fun n => by
    have := h.shown n
    simp only [dropped, List.mem_append, List.mem_filter, List.mem_range, List.mem_singleton, decide_eq_true_eq, Option.mem_def]
    refine ⟨fun w => w.elim (fun w => (this.1 w).imp fun _ w => ⟨w.1, w.2.imp .inl .inl⟩) fun ⟨_, _, y, e, w⟩ => ⟨y, e, w.imp .inr .inr⟩, fun ⟨y, e, w⟩ => ?_⟩
    by_cases m : n ∈ s.ring.shown
    · exact .inl m
    · have no (w : y.sender ∈ s.vault.fallen ∨ y.host ∈ s.vault.fallen) := m (this.2 ⟨y, e, w⟩)
      exact .inr ⟨(List.getElem?_eq_some_iff.1 e).1, m, y, e, w.imp (·.resolve_left fun v => no (.inl v)) (·.resolve_left fun v => no (.inr v))⟩
  fine := fun z m => (h.fine z m).mono ⟨rfl, rfl, List.subset_append_left .., List.subset_append_left .., List.prefix_refl _, fun _ => id, fun _ => id⟩ }
theorem inv_of {x : Svc G} {r} (ok : c.Rule x) (h : Inv W c s) (e : Ends W s x r) : Inv W (Ghost.next o c x r.1) r.2 := by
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
      | flow j a =>
        exact h.next nofun (fun y m u => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; exact (u (refused_flow.1 f)).elim) nofun
      | send u t j =>
        exact h.next (fun y m v => by cases List.mem_singleton.1 m; exact (f.elim v fun w => w (h.drew _ ok.2 v)).elim) nofun nofun
      | old κ x =>
        cases x with
        | nonce u => exact h.next nofun nofun fun y m v => by cases List.mem_singleton.1 m; exact (f.elim v id).elim
        | _ => exact h.next nofun nofun nofun
    have hi : i ∉ s.vault.fallen := fun u => f (.inl u)
    replace e := (if_neg f).mp e
    cases x with
    | cts | wide => rw [show r.2 = s from e]; exact h.next nofun nofun nofun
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
      | _ => exact h.next nofun nofun nofun

/-! ## What the code reads -/
variable {x : Svc G}
theorem only_atom {a : Atom G} (h : Fit s x a) : Only (Fit s x) (atom a) := ⟨h, fun _ => trivial⟩
theorem only_mapM {Q : Type} {R : Q → Type} {P : Q → Prop} {f : α → Prog Q R β} {l : List α} (h : ∀ a ∈ l, Only P (f a)) : Only P (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons a l ih => rw [List.mapM_cons]; exact (h a (.head _)).bind fun _ => (ih fun b m => h b (.tail _ m)).bind fun _ => trivial
theorem only_pub (y : Point G) : Only (Fit s x) (pub s.vault y) :=
  ask_both s.vault (rd := spared cell extra) (rest := fun | .keyed y u => atom (.keyed y u) | x => cell (.base x)) (rd' := spared cell extra)
    (rest' := pub s.vault) (fun _ p _ => Only (Fit s x) p) y
    (fun c u => by
      cases u with
      | key | mark => exact ⟨rfl, fun _ => trivial⟩
      | echo w => exact ⟨⟨rfl, (opened_pair w).imp id .inl⟩, fun _ => trivial⟩
      | _ => exact ⟨trivial, fun _ => trivial⟩) (by cases y <;> exact ⟨trivial, fun _ => trivial⟩)
theorem only_more (h : ∀ z ∈ s.vault.draws, z.i ∈ s.vault.fallen) (y : More G) : Only (Fit s x) (more s.vault y) := by
  cases y with
  | coins y t i j =>
    rw [more]; cases e : s.vault.draws.find? _ with
    | none => exact ⟨trivial, fun _ => trivial⟩
    | some z =>
      dsimp only [Option.elim]; split
      exacts [⟨.inl (h z (List.mem_of_find?_eq_some e)), fun _ => trivial⟩, ⟨trivial, fun _ => trivial⟩]
  | _ => exact ⟨trivial, fun _ => trivial⟩
theorem only_key {i j a} {u : Keyed G} (v : s'.vault = s.vault) (n : (s.enter W i j a).named ⊆ s'.named) (p : u.pair = pairOf i j)
    (e : ∀ b d w y, u = .echo b d w y → Echo s'.vault.fallen x a b d w y) : Only (Fit s' x) (key W s i j a u) := by
  rw [key]; cases f : s.found W i j a with
  | none =>
    cases a with
    | some a =>
      obtain ⟨z, m, w⟩ := s.enter_has W i j a
      exact (List.find?_eq_none.1 f z m (decide_eq_true w)).elim
    | none => cases u; exacts [⟨rfl, fun _ => trivial⟩, ⟨⟨rfl, e _ _ _ _ rfl⟩, fun _ => trivial⟩, ⟨rfl, fun _ => trivial⟩]
  | some z =>
    obtain ⟨b, rfl, f⟩ := Option.bind_eq_some_iff.1 f
    have m := n (List.mem_of_find?_eq_some f)
    have w := List.find?_some f
    replace w := of_decide_eq_true w
    cases w
    dsimp only [Option.elim]; split
    · next k => exact ⟨⟨m, k, p, e⟩, fun _ => trivial⟩
    · next k => exact (only_atom (a := .value z) ⟨m, k⟩).bind fun y => v ▸ only_pub (.keyed y u)
theorem only_old (h : Inv W c s) {i κ} {y : Want G} (hi : i ∉ s.vault.fallen) (r : ∀ j ∈ peers i y, ∀ a ∈ κ j, (i, j, a) ∈ c.used) :
    Only (Fit s (.wish i (.old κ y))) (answering i (fun z => atom (.ora z)) (pub s.vault) cell (fun j => key W s i j (κ j)) y) := by
  have k (j) (m : j ∈ peers i y) (u : Keyed G) (p : u.pair = pairOf i j)
      (e : ∀ b d w v, u = .echo b d w v → Echo s.vault.fallen (.wish i (.old κ y)) (κ j) b d w v) : Only (Fit s (.wish i (.old κ y))) (key W s i j (κ j) u) := by
    refine only_key rfl ?_ p e
    cases w : κ j with
    | none => exact fun _ => id
    | some a => rewrite [Chest.enter_known W s (h.used _ (r j m a w) hi)]; exact fun _ => id
  cases y with
  | ora | nonce | seeds => exact ⟨trivial, fun _ => trivial⟩
  | hash x => exact only_pub (.hash x)
  | pub => exact only_pub _
  | runKey j rid => exact k j (.head _) (.run ..) rfl nofun
  | tag j v e => exact k j (.head _) (.echo ..) rfl fun _ _ _ _ w => by cases w; exact .inr (.inr (.inl ⟨κ, rfl, rfl⟩))
  | check j v e y =>
    exact (k j (.head _) (.echo j i v e) (pair_comm ..) fun _ _ _ _ w => by cases w; exact .inr (.inr (.inr ⟨κ, y, rfl, rfl⟩))).map _
  | expects v j => exact (k j (.head _) (.mark .view j i v) (pair_comm ..) nofun).map _
  | due v S => exact (only_mapM fun j m => k j m (.mark .view j i v) (pair_comm ..) nofun).map _
  | close l v S last m =>
    refine (only_mapM fun j m => k j m (.mark l i j v) rfl nofun).bind fun _ => (only_mapM fun j m => k j m (.mark l j i v) (pair_comm ..) nofun).bind fun due => ?_
    cases last
    · exact (only_pub (.cover ..)).bind fun _ => trivial
    · exact (only_mapM fun y _ => only_pub (.markHash v y.1 i y.2)).bind fun _ => (only_pub (.cover ..)).bind fun _ => trivial
theorem only_code (ok : c.Rule x) (h : Inv W c s) : Only (Fit (ahead W s x) x) (code W x s) := by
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
    | cts => exact ⟨trivial, fun _ => trivial⟩
    | send u t j =>
      rw [wishing, Chest.send]; cases s.sends.lookup (i, u, t, j)
      exacts [(only_atom (a := .extra (.coins i u t j)) (.inr rfl)).map _, trivial]
    | flow j a rid out =>
      rw [ahead, if_neg hi]
      exact (only_key (u := .run rid (pairOf i j)) (enter_vault ..) (fun _ => id) rfl nofun).bind fun y => (enter_vault (W := W) (s := s) i j a ▸ only_pub (.streams ..)).map _
    | wide => exact ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩
theorem inv_ahead (ok : c.Rule x) (h : Inv W c s) : Inv W c (ahead W s x) := by
  unfold ahead; split
  · split
    exacts [h, h.enter ‹_› ok]
  · exact h
theorem keeps : Keeps := fun _ W _ _ s x ok h => ⟨(ahead_both x).1, (ahead_both x).2, only_code ok.1 h,
  leaves_mono (ends W s x) fun _ u => ⟨inv_of ok.1 h u, after_of u⟩, (inv_ahead ok.1 h).fine⟩
end MoulinMajority.Adaptive.Sealed.Keys.Veiled

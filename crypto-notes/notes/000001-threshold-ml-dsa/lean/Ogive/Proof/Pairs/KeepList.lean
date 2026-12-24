import Ogive.Proof.Pairs.KeepListFacts
import Ogive.Proof.Pairs.BaseReal
import Ogive.Proof.Pairs.GoodSmall
/-! # List keeps the invariant -/
noncomputable section
namespace Ogive.Pairs.Sym
open Classical Function Common Common.Hop Keeper
open Ogive.Front (Shadow AllListed)
open Ogive.Pairs.Front (InB Hid)
variable {slots : Bool} {Γ : Setting} {a : Rho × Mat} {s rest : Pair} {g : Table slots Γ} {v : Vals slots Γ} {ℓ ℓ₂ ℓ' : Trace slots Γ}
  {t t₂ t' : Shadow (.pairs slots) Γ} {σ : State slots Γ} {i : Γ.Party} {r : Ask (.pairs slots) Γ} {P : Pool slots Γ} {l : List Attempt} {d₁ : Hash}
namespace ListStep
variable (r d₁) in
/-- The calls before the opening. -/
def Early : Op slots Γ → Prop
  | .pub _ | .check _ => True | .mark (.seat pid S) => pid = r.pid ∧ S = r.S | .mark (.home d pid S) => d = d₁ ∧ pid = r.pid ∧ S = r.S | _ => False
theorem Early.listy {x live} (h : Early r d₁ x) : Listy a s rest g v i r P l d₁ live x := by
  rcases x with _ | _ | _ | _ | _ | _ | _ | _ | _ | y
  exacts [True.intro, h.elim, h.elim, h.elim, h.elim, h.elim, h.elim, h.elim, True.intro, by
    cases y <;> first | exact h.elim | exact ⟨h.2, .inl h.1⟩ | exact h]
theorem Placing.listy {x} {lv : List Bool} (h : Placing a s rest g d₁ r l 0 (0 + lv.length) x) : Listy a s rest g v i r P l d₁ (some lv) x := by
  rcases x with _ | _ | _ | _ | _ | _ | _ | _ | _ | y
  exacts [True.intro, let ⟨k, _, q, z⟩ := h; ⟨lv, k, rfl, by omega, z⟩, True.intro, h.elim, True.intro, h.elim, h.elim, h.elim, True.intro, by
    cases y <;> first | exact h.elim | exact ⟨h.1, .inr h.2⟩ | exact ⟨h.1, let ⟨k, _, q, z⟩ := h.2; ⟨lv, k, rfl, by omega, z⟩⟩]
theorem guarded_cons {x} (c : Guarded ℓ') (n : ∀ h, x ≠ .make h) (n' : ∀ i l pid b K ct, x ≠ .mark (.opens i l pid b K ct))
    (z : ∀ pid S d κ k, ¬ Shut (x :: ℓ') (.shf pid S d κ k)) : Guarded (x :: ℓ') :=
  ⟨fun pid S p b K h l ct m pid' b' K' m' => c.1 pid S p b K (h.anti (List.subset_cons_self _ _) ((List.mem_cons.1 h.1).resolve_left (n _).symm)) l ct
    ((List.mem_cons.1 m).resolve_left (n' _ _ _ _ _ _).symm) pid' b' K' ((List.mem_cons.1 m').resolve_left (n' _ _ _ _ _ _).symm), fun pid S d κ k h => (z pid S d κ k h).elim⟩
theorem no_shut {live} (I : Inv a s rest g v ℓ σ t) (e : Ext (Listy a s rest g v i r P l d₁ live) ℓ ℓ' t t')
    (u : ∀ lv, live = some lv → .unlock ((List.range lv.length).map (.shf r.pid r.S d₁ (pieceA g d₁ r))) ∈ ℓ') (pid S d κ k) : ¬ Shut ℓ' (.shf pid S d κ k) := fun h => by
  rcases e.new _ h.1 with m | ⟨lv, n, z, lt, q⟩
  · exact I.lists.shut pid S d κ k (h.anti e.sub m)
  · exact h.2 _ (u lv z) (q ▸ List.mem_map_of_mem (List.mem_range.2 lt))
theorem seats {live} (F : Finds a s rest g ℓ' σ i r P l d₁) (I : Inv a s rest g v ℓ σ t) (e : Ext (Listy a s rest g v i r P l d₁ live) ℓ ℓ' t t') (pid S)
    (m : Has ℓ' (.seat pid S)) : Pooled g ℓ' pid S := by
  rcases e.new _ m with m | ⟨rfl, rfl | ⟨y, my, rfl⟩⟩
  exacts [(I.pools.seat _ _ m).mono e.sub, F.listing.pool, (F.listing.taken y my).pooled]
theorem Finds.mono (F : Finds a s rest g ℓ₂ σ i r P l d₁) (e : ℓ₂ ⊆ ℓ') : Finds a s rest g ℓ' σ i r P l d₁ := ⟨F.admits, F.none, F.listing.mono e⟩
variable (a s rest g v σ i r P l d₁) in
/-- Where a List stands after its opening. -/
structure Mid (live : Option (List Bool)) (ℓ ℓ' : Trace slots Γ) (t t' : Shadow (.pairs slots) Γ) : Prop where
  (clean : Clean ℓ' g v) (table : Tabled g ℓ' t') (ext : Ext (Listy a s rest g v i r P l d₁ live) ℓ ℓ' t t') (finds : Finds a s rest g ℓ' σ i r P l d₁)
  (opening : Opening a s rest g v σ i r l d₁ ℓ' live) (home : Has ℓ' (.home d₁ r.pid r.S))
theorem Mid.cons {live x} (h : Mid a s rest g v σ i r P l d₁ live ℓ ℓ' t t') (k : Listy a s rest g v i r P l d₁ live x) (c : Clean (x :: ℓ') g v)
    (tb : Tabled g (x :: ℓ') t') : Mid a s rest g v σ i r P l d₁ live ℓ (x :: ℓ') t t' :=
  ⟨c, tb, h.ext.cons k, h.finds.mono (List.subset_cons_self _ _), h.opening.mono (List.subset_cons_self _ _), List.mem_cons_of_mem _ h.home⟩
theorem Mid.grow {live ℓ'' t''} (h : Mid a s rest g v σ i r P l d₁ live ℓ ℓ' t t') (e : Ext (Listy a s rest g v i r P l d₁ live) ℓ' ℓ'' t' t'') (c : Clean ℓ'' g v)
    (tb : Tabled g ℓ'' t'') : Mid a s rest g v σ i r P l d₁ live ℓ ℓ'' t t'' := ⟨c, tb, h.ext.trans e, h.finds.mono e.sub, h.opening.mono e.sub, e.sub h.home⟩
theorem opening_safe (hv : Solves g v) (I : Inv a s rest g v ℓ σ t) (c₀ : Sound ℓ) (F : Finds a s rest g ℓ₂ σ i r P l d₁) (c : Clean ℓ₂ g v) (tb : Tabled g ℓ₂ t₂)
    (e : Ext (Early r d₁) ℓ ℓ₂ t t₂) (home : Has ℓ₂ (.home d₁ r.pid r.S)) (all : AllListed (⟨i, d₁, r⟩ :: σ.log) r.S d₁) (y) :
    T a s g v (opening a.2 (sumOf a s rest) rest r.pid r.S d₁ ⟨r.pid, muOf a s rest g r.msg, l, y⟩ t₂) ℓ₂
      fun y ℓ' => Mid a s rest g v σ i r P l d₁ (some y.1) ℓ ℓ' t y.2 := by
  have q := I.lists.quiet _ (F.quiet I c e.sub)
  rw [opening]
  refine bind_run (K := Early r d₁) (fun _ => True.intro) (noDraw_coinOf _ _ _ _) (wide_askable.coinOf (askable_other F.listing.pool.1) _) c tb
    fun ℓ₃ t₃ c₃ tb₃ e₃ _ => ?_
  rw [show eval g (coinOf r.pid r.S d₁ (hidden Γ + 1)) = pieceA g d₁ r by rw [pieceA]]
  have e₃' := e.trans e₃
  refine bind_mark ⟨fun κ m => (q.2.2.1 κ (e₃'.old m id)).elim, True.intro⟩ tb₃ fun c₄ tb₄ => tri_codeBind.2 ?_
  let K : Op slots Γ → Prop := fun x => Early r d₁ x ∨ x = .mark (.known d₁ (pieceA g d₁ r))
  have e₄ : Ext K ℓ (.mark (.known d₁ (pieceA g d₁ r)) :: ℓ₃) t t₃ := (e₃'.mono fun _ => .inl).cons (.inr rfl)
  have i₄ : ℓ₂ ⊆ .mark (.known d₁ (pieceA g d₁ r)) :: ℓ₃ := List.Subset.trans e₃.sub (List.subset_cons_self _ _)
  have sec : Secret _ r.S d₁ := secret_ext (F.secret I c e.sub c₀) e₄ (fun _ => nofun) nofun fun _ => nofun
  have B : Before a s rest g v d₁ r l 0 (.mark (.known d₁ (pieceA g d₁ r)) :: ℓ₃) t₃ :=
    ⟨c₄, tb₄, F.listing.mono i₄, fun pid S m => (e₄.new _ m).elim (fun m => (I.pools.seat _ _ m).mono e₄.sub) (by
        rintro (⟨rfl, rfl⟩ | z); exacts [F.listing.pool.mono i₄, nomatch z]), i₄ home, List.mem_cons_self, sec,
      fun x m => (F.ready_all I c e.sub all x m).mono e₄.sub (e₄.ready ▸ List.Subset.refl _), fun k _ m => q.2.1 _ _ _ _ (e₄.old m nofun),
      fun k pid j _ p w mu x b m => F.unplaced I c e.sub all p w mu x b (e₄.old m nofun)⟩
  refine (place_safe hv _ 0 _ _ rfl B).mono fun ⟨lv, t₅⟩ ℓ₅ A => ?_
  have e₅ : Ext (Listy a s rest g v i r P l d₁ (some lv)) ℓ ℓ₅ t t₅ :=
    (e₄.mono fun _ k => k.elim Early.listy fun z => z ▸ ⟨rfl, rfl⟩).trans (A.ext.mono fun _ => Placing.listy)
  have i₅ : ℓ₂ ⊆ ℓ₅ := List.Subset.trans i₄ A.ext.sub
  have sz : 0 + lv.length ≤ max 0 l.length ∧ (0 < l.length → 1 ≤ lv.length) := A.size
  have one := F.listing.size.1
  have ku : Listy a s rest g v i r P l d₁ (some lv) (.unlock ((List.range lv.length).map (.shf r.pid r.S d₁ (pieceA g d₁ r)))) := fun h m =>
    let ⟨k, _, z⟩ := List.mem_map.1 m; ⟨k, z.symm⟩
  refine bind_op ⟨⟨List.nodup_range.map fun _ _ z => by injection z, fun h m => ?_⟩,
    guarded_cons A.clean.guarded nofun nofun (no_shut I (e₅.cons ku) fun _ z => by cases z; exact List.mem_cons_self)⟩ A.table fun c₆ tb₆ => ?_
  · obtain ⟨k, lt, rfl⟩ := List.mem_map.1 m
    exact ⟨True.intro, by simpa using (A.made k (List.mem_range.1 lt)).1, fun u m => sec.1 u (A.ext.old m id) _ _ _ _⟩
  have ko : Listy a s rest g v i r P l d₁ (some lv) (.mark (.opened d₁)) := ⟨rfl, rfl⟩
  refine bind_mark ⟨True.intro, guarded_cons c₆.guarded nofun nofun (no_shut I ((e₅.cons ku).cons ko) fun _ z => by cases z; simp)⟩ tb₆ fun c₇ tb₇ => ?_
  have up : ℓ₅ ⊆ _ := List.Subset.trans (List.subset_cons_self (.unlock ((List.range lv.length).map (.shf r.pid r.S d₁ (pieceA g d₁ r)))) _)
    (List.subset_cons_self (.mark (.opened d₁)) _)
  refine ⟨c₇, tb₇, (e₅.cons ku).cons ko, F.mono (List.Subset.trans i₅ up), ⟨all, List.mem_cons_self, ⟨⟨sz.2 one, (by omega : lv.length ≤ l.length)⟩, fun k lt => ?_, fun k lt => ?_,
    fun lt => ?_⟩, by simp, fun k lt x m => ?_⟩, up (i₅ home)⟩
  · simpa only [Nat.zero_add] using A.flag k lt
  · simpa only [Nat.zero_add] using A.early k lt
  · simpa only [Nat.zero_add] using (A.last (by simpa using lt)).2
  · exact up (by simpa only [Nat.zero_add] using (A.made k lt).2 x (by simpa using m))
theorem via_safe {live} (hv : Solves g v) (I : Inv a s rest g v ℓ σ t) (h : Mid a s rest g v σ i r P l d₁ live ℓ ℓ' t t') (listed : Has ℓ' (.listed i d₁)) :
    T a s g v (via r.pid P.S P.p (P.more.string.getD 0) (.across d₁) t') ℓ' fun y ℓ'' => ℓ' ⊆ ℓ'' ∧ Mid a s rest g v σ i r P l d₁ live ℓ ℓ'' t y.2 ∧
      y.1 = eval g ((Under.across d₁).read (eval g (taken r.pid P.S P.p (P.more.string.getD 0)))) := by
  have F := h.finds
  have seated : Seated _ P.S := F.set ▸ F.listing.pool.1
  have at' : P.S P.p = i := F.set ▸ (F.seat I).1
  refine Tri.mono (Tri.add (P := fun y ℓ'' => ℓ' ⊆ ℓ'' ∧ Mid a s rest g v σ i r P l d₁ live ℓ ℓ'' t y.2) ?_
    (Tri.exact (((reach_askable seated).via (ans := answers a.2 s g v) (G := g) (fun _ => rfl) ..).1 t'))) fun y ℓ'' q =>
      ⟨q.1.1, q.1.2, by rw [q.2.1]; exact (hv.agrees a.2 s).via ..⟩
  rw [via]
  refine tri_ite.2 ⟨fun b => step_run (K := Listy a s rest g v i r P l d₁ live) (fun _ => True.intro)
    (noDraw_bind (noDraw_taken _ _ _ _) fun _ => noDraw_read _ _) (.bind (only_taken (askable_taken seated b)) fun _ => wide_askable.read ..) h.clean h.table
    fun ℓ₁ t₁ c₁ tb₁ e₁ _ => ⟨e₁.sub, h.grow e₁ c₁ tb₁⟩, fun b => ?_⟩
  have home : Has ℓ' (.home d₁ r.pid P.S) := F.set ▸ h.home
  have gm : groupOf (mateOf P.p) = hidden Γ := by rw [group_mate, ne_iff_succ.1 b, two_succ]
  refine bind_op ⟨True.intro, ?_, gm⟩ h.table fun c₁ tb₁ => ?_
  · simp only [Look.reads, List.forall_mem_cons, Proper, mate_mate]
    exact ⟨h.clean.sound.seat_of_home home, ⟨(seated_inB seated).2 gm, fun m => b ((seated_inB seated).1 m)⟩, nofun⟩
  have h₁ := h.cons (x := .look (.string r.pid P.S (mateOf P.p))) True.intro c₁ tb₁
  rw [show answers a.2 s g v (.look (.string r.pid P.S (mateOf P.p))) = (Look.string r.pid P.S (mateOf P.p)).view a.2 s v by rw [answers]]
  generalize hδ : P.more.string.getD 0 + (Look.string r.pid P.S (mateOf P.p)).view a.2 s v = δ
  have last {ℓ₃} (h₃ : Mid a s rest g v σ i r P l d₁ live ℓ ℓ₃ t t') (i₃ : ℓ' ⊆ ℓ₃) (k : δ = 0 ∨ Has ℓ₃ (.took (P.S P.p) r.pid δ)) :
      T a s g v (op (.get (.under r.pid P.S P.p δ (.across d₁))) t') ℓ₃ fun y ℓ'' => ℓ' ⊆ ℓ'' ∧ Mid a s rest g v σ i r P l d₁ live ℓ ℓ'' t y.2 :=
    step_op ⟨True.intro, ⟨b, i₃ home, k⟩, .inr (.inr (.inl (at' ▸ i₃ listed)))⟩ h₃.table fun c₄ tb₄ =>
      ⟨List.Subset.trans i₃ (List.subset_cons_self _ _), h₃.cons True.intro c₄ tb₄⟩
  refine tri_ite.2 ⟨fun n => bind_mark ⟨fun δ' m => ?_, True.intro⟩ tb₁ fun c₂ tb₂ => last (h₁.cons ⟨at', rfl, hδ.symm⟩ c₂ tb₂)
    (List.Subset.trans (List.subset_cons_self _ _) (List.subset_cons_self _ _)) (.inr List.mem_cons_self),
    fun n => last h₁ (List.subset_cons_self _ _) (.inl (not_not.1 n))⟩
  rcases h₁.ext.new _ m with m | ⟨-, -, z⟩
  · obtain ⟨x, z, z'⟩ := (I.pools.took _ _ _ (at' ▸ m)).2 P F.admits.1
    rw [z', ← hδ, z]; rfl
  · exact z.trans hδ
theorem tail_safe {live} {σ' : State slots Γ} {Q} (hv : Solves g v) (I : Inv a s rest g v ℓ σ t) (M : Mid a s rest g v σ i r P l d₁ live ℓ ℓ' t t')
    (k : ∀ ℓ₈ t₈, Mid a s rest g v σ i r P l d₁ live ℓ ℓ₈ t t₈ → Has ℓ₈ (.listed i d₁) → Q (((eval g (halfOf r.pid P.S d₁ (groupOf P.p) P.p),
      eval g ((Under.across d₁).read (eval g (taken r.pid P.S P.p (P.more.string.getD 0))))), σ'), t₈) ℓ₈) :
    T a s g v ((do
      mark (.listed i d₁)
      let half ← if groupOf P.p = hidden Γ then op (.get (.str r.pid P.S (.half d₁ (P.S P.p)))) else run (halfOf r.pid P.S d₁ (groupOf P.p) P.p)
      pure ((half, ← via r.pid P.S P.p (P.more.string.getD 0) (.across d₁)), σ') : Code slots Γ ((Key × Key) × State slots Γ)) t') ℓ' Q := by
  have F := M.finds
  have seated : Seated _ P.S := F.set ▸ F.listing.pool.1
  have at' : P.S P.p = i := F.set ▸ (F.seat I).1
  have kl : Listy a s rest g v i r P l d₁ live (.mark (.listed i d₁)) := ⟨rfl, rfl⟩
  refine bind_mark ⟨True.intro, guarded_cons M.clean.guarded nofun nofun (no_shut I (M.ext.cons kl) fun lv z => by
    subst z; exact List.mem_cons_of_mem _ M.opening.2.2.2.1)⟩ M.table fun c₆ tb₆ => ?_
  have M₆ := M.cons kl c₆ tb₆
  have last {ℓ₇ t₇} (M₇ : Mid a s rest g v σ i r P l d₁ live ℓ ℓ₇ t t₇) (listed : Has ℓ₇ (.listed i d₁)) : T a s g v ((do
      pure ((eval g (halfOf r.pid P.S d₁ (groupOf P.p) P.p), ← via r.pid P.S P.p (P.more.string.getD 0) (.across d₁)), σ') :
        Code slots Γ ((Key × Key) × State slots Γ)) t₇) ℓ₇ Q :=
    tri_codeBind.2 ((via_safe hv I M₇ listed).mono fun ⟨_, t₈⟩ ℓ₈ ⟨i₈, M₈, ha⟩ => by cases ha; exact k ℓ₈ t₈ M₈ (i₈ listed))
  refine tri_ite.2 ⟨fun b => bind_op ⟨True.intro, c₆.sound.seat_of_home (F.set ▸ M₆.home), .inl (at' ▸ List.mem_cons_self)⟩ tb₆ fun c₇ tb₇ => ?_,
    fun b => bind_run (K := Listy a s rest g v i r P l d₁ live) (fun _ => True.intro) (noDraw_halfOf _ _ _ _ _) (wide_askable.halfOf (askable_pool seated b) ..) c₆ tb₆
      fun ℓ₇ t₇ c₇ tb₇ e₇ _ => last (M₆.grow e₇ c₇ tb₇) (e₇.sub List.mem_cons_self)⟩
  rw [show answers a.2 s g v (.get (.str r.pid P.S (.half d₁ (P.S P.p)))) = eval g (halfOf r.pid P.S d₁ (groupOf P.p) P.p) by rw [b]; exact hv.keeps.half ..]
  exact last (M₆.cons True.intro c₇ tb₇) (by simp)
theorem real_list (k : σ.key = some rest) : eval g (reply₀ a (some s) (.inr (.list i r)) (σ.read s v)) =
    (eval g (Ogive.list (keyOf a s rest) (σ.keepers i) r (·.string.isSome)
      fun _ => (⟨r.w, none, r.pid, r.S, none, fun _ => none, fun _ => none⟩ : After slots Γ)).run).elim (none, σ.read s v) fun y =>
      (some (eval g (halfOf r.pid y.2.1.S y.1 (groupOf y.2.1.p) y.2.1.p),
        eval g ((Under.across y.1).read (eval g (taken r.pid y.2.1.S y.2.1.p (y.2.1.more.string.getD 0))))),
        State.read s v { σ with keepers := update σ.keepers i y.2.2, log := ⟨i, y.1, r⟩ :: σ.log }) := by
  have m := list_map (After.read v) (σ.keepers i) (keyOf a s rest) r (·.string.isSome)
    fun _ => (⟨r.w, none, r.pid, r.S, none, fun _ => none, fun _ => none⟩ : After slots Γ)
  have e : (σ.read s v).key = some (piecesOf Γ s rest) := by rw [State.read, k]; rfl
  simp only [reply₀, Pairs.answer, eval_orElse, eval_optionBind, eval_need, e, Option.bind_some, vector_pieces, Pairs.list]
  erw [m]
  rw [eval_optionMap]
  cases eval g (Ogive.list (keyOf a s rest) (σ.keepers i) r (·.string.isSome)
    fun _ => (⟨r.w, none, r.pid, r.S, none, fun _ => none, fun _ => none⟩ : After slots Γ)).run with
  | none => rfl
  | some y =>
    simp only [Option.map_some, Option.bind_some, eval_up, eval_bind, eval_pure, eval_optionPure, Option.elim_some, Under.read, State.read, k]
    congr 2; funext j; simp only [update_apply]; split_ifs <;> rfl
end ListStep
open ListStep in
theorem keepsList : KeepsList := by
  intro slots Γ a s g v hv x σ₀ ⟨σ, t⟩ ℓ hx G c
  rcases x with _ | ⟨_ | _ | _ | _ | _ | _ | ⟨i, r⟩ | _ | _⟩ <;> try exact hx.elim
  obtain rfl := G.read
  refine safe_iff.2 (tri_map.2 (tri_orElse.2 (tri_need.2 ⟨fun k => ?_, fun rest k => ?_⟩)))
  · have e : eval g (reply₀ a (some s) (.inr (.list i r)) (σ.read s v)) = (none, σ.read s v) := by
      have : (σ.read s v).key = none := by rw [State.read, show σ.key = none from k]; rfl
      simp only [reply₀, Pairs.answer, eval_orElse, eval_optionBind, eval_need, this, Option.bind_none, Option.elim_none]
    rw [e]; exact ⟨rfl, G⟩
  have I : Inv a s rest g v ℓ σ t := G.inv _ k
  rw [real_list k]
  refine tri_optionBind.2 (tri_mk.2 (safe_run (noDraw_list _ _ _ _ _) c ((wide_askable.list ..).asked g) fun c₁ => ?_))
  have G₁ := G.pubs c.sound c₁
  generalize hℓ : List.map Op.pub _ ++ ℓ = ℓ₁ at c₁ G₁ ⊢
  generalize ht : grown g t _ = t₁ at G₁ ⊢
  have e₁ {K : Op slots Γ → Prop} (pub : ∀ z, K (.pub z)) : Ext K ℓ ℓ₁ t t₁ := hℓ ▸ ht ▸ ⟨List.subset_append_right _ _, fun x m =>
    (List.mem_append.1 m).symm.imp_right fun m => by obtain ⟨z, -, rfl⟩ := List.mem_map.1 m; exact pub z, rfl, rfl, rfl, rfl⟩
  rcases z : eval g (Ogive.list (keyOf a s rest) (σ.keepers i) r (·.string.isSome)
    fun _ => (⟨r.w, none, r.pid, r.S, none, fun _ => none, fun _ => none⟩ : After slots Γ)).run with _ | ⟨d₁, P, k'⟩
  · erw [z]; exact ⟨rfl, G₁⟩
  erw [z]
  obtain ⟨l, ad, hd, no, rfl⟩ := (eval_list _ _).1 z
  have F : Finds a s rest g ℓ₁ σ i r P l d₁ := ⟨ad, no, hd ▸ listing_of I c₁ (e₁ (K := fun _ => True) fun _ => True.intro).sub ad
    (hℓ ▸ List.mem_append_left _ (List.mem_map_of_mem (list_asked ad).1)) (hℓ ▸ List.mem_append_left _ (List.mem_map_of_mem (list_asked ad).2))⟩
  have seated : Seated _ P.S := F.set ▸ F.listing.pool.1
  have at' : P.S P.p = i := F.set ▸ (F.seat I).1
  have e₁ : Ext (Early r d₁) ℓ ℓ₁ t t₁ := e₁ fun _ => True.intro
  simp only [Option.elim_some]
  rw [show eval g (digest fips (keyOf a s rest) r.msg) = muOf a s rest g r.msg by rw [muOf]]
  refine tri_lift.2 ?_
  rw [Sym.seated, LawfulMonad.bind_assoc]
  refine bind_check ⟨at', at' ▸ seated_inB seated⟩ G₁.table fun c₂ tb₂ => bind_mark ⟨⟨seated, fun S' m => ?_⟩, True.intro⟩ tb₂ fun c₃ tb₃ => ?_
  · exact ((seats (live := none) F I (e₁.mono fun _ => Early.listy) _ _ (by simpa using m)).unique c₁ F.listing.pool).trans F.set
  have e₃ := (e₁.cons (y := .check (P.S P.p = i ∧ (InB i ↔ groupOf P.p = hidden Γ))) True.intro).cons (y := .mark (.seat r.pid P.S)) ⟨rfl, F.set.symm⟩
  refine bind_mark ⟨⟨List.mem_cons_self, fun pid' S' m => ?_⟩, True.intro⟩ tb₃ fun c₄ tb₄ => ?_
  · rcases e₃.new _ m with m | ⟨-, q, q'⟩
    · obtain ⟨d, r', l', rfl, rfl, w⟩ := I.lists.home _ _ _ m
      obtain rfl : r' = r := home_unique c₁ (w.imp (·.imp_right (·.mono e₁.sub)) fun ⟨x, w⟩ => ⟨x, w.mono e₁.sub⟩) (.inl ⟨rfl, F.listing⟩)
      exact ⟨rfl, F.set⟩
    · exact ⟨q, q'.trans F.set⟩
  have e₄ := e₃.cons (y := .mark (.home d₁ r.pid P.S)) ⟨rfl, rfl, F.set.symm⟩
  have F₄ : Finds a s rest g (.mark (.home d₁ r.pid P.S) :: .mark (.seat r.pid P.S) :: .check (P.S P.p = i ∧ (InB i ↔ groupOf P.p = hidden Γ)) :: ℓ₁) σ i r P l d₁ :=
    F.mono fun _ m => by simp [m]
  have home : Has (.mark (.home d₁ r.pid P.S) :: .mark (.seat r.pid P.S) :: .check (P.S P.p = i ∧ (InB i ↔ groupOf P.p = hidden Γ)) :: ℓ₁) (.home d₁ r.pid r.S) :=
    F.set ▸ List.mem_cons_self
  have fin {live ℓ₈ t₈} (M : Mid a s rest g v σ i r P l d₁ live ℓ ℓ₈ t t₈) (listed : Has ℓ₈ (.listed i d₁)) :
      Good a s g v (State.read s v { next a s rest g σ i r l d₁ live with live := σ.live }) (next a s rest g σ i r l d₁ live, t₈) ℓ₈ := G.frame k c.sound M.clean
    (frame_list M.finds I M.clean M.ext M.opening listed M.home) (by simp only [State.read]) M.table rfl rfl
  refine tri_ite.2 ⟨fun all => ?_, fun n => ListStep.bind_pure (tail_safe (live := none) hv I ⟨c₄, tb₄, e₄.mono fun _ => Early.listy, F₄, n, home⟩
    fun _ _ M listed => by dsimp only [Option.elim]; exact ⟨rfl, fin M listed⟩)⟩
  rw [show (Keeper.listed (σ.keepers i) r d₁ (muOf a s rest g r.msg) l (⟨r.w, none, r.pid, r.S, none, fun _ => none, fun _ => none⟩ : After slots Γ)).lists d₁ =
    some ⟨r.pid, muOf a s rest g r.msg, l, ⟨r.w, none, r.pid, r.S, none, fun _ => none, fun _ => none⟩⟩ by
      simp only [Keeper.listed, Keeper.setList, update_self], Option.elim_some]
  exact tri_codeBind.2 (tri_codeMap.2 ((opening_safe hv I c.sound F₄ c₄ tb₄ e₄ home all _).mono fun _ _ M => tail_safe hv I M fun _ _ M listed => by dsimp only [Option.elim]; exact ⟨rfl, fin M listed⟩))
end Ogive.Pairs.Sym

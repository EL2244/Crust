import MoulinHelped.Proof.CallSteps
noncomputable section
namespace MoulinHelped.ByteBlame.Road
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Keep MoulinHelped.Linking.Mch
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β ι : Type} {k : Kit G} {g : Fix'} {s s' : Wires G} {σ σ' σ'' : Mach G}

theorem path_bind {p : Prog (Vault G) Vault.Reply α} {f : α → Prog (Vault G) Vault.Reply β} {b} (h : Path k g (p.bind f) σ b σ') :
    ∃ a σ₁, Path k g p σ a σ₁ ∧ Path k g (f a) σ₁ b σ' := by
  induction p generalizing σ with
  | ret a => exact ⟨a, σ, ⟨rfl, rfl⟩, h⟩
  | draw q u ih => obtain ⟨x, m, h⟩ := h; obtain ⟨a, σ₁, v, w⟩ := ih x h; exact ⟨a, σ₁, ⟨x, m, v⟩, w⟩
  | ask x u ih => obtain ⟨y, σ₀, m, h⟩ := h; obtain ⟨a, σ₁, v, w⟩ := ih y h; exact ⟨a, σ₁, ⟨y, σ₀, m, v⟩, w⟩
theorem Step.does (ok : k.Ok) {x y} (h : Step k g x σ y σ') : Does k g x (view σ) y (view σ') := Mch.does k g ok x σ _ h.1
theorem path_runs (ok : k.Ok) {P : β → Mach G → Prop} {p : Prog (Vault G) Vault.Reply β} {b} (u : Runs k g P p (view σ))
    (h : Path k g p σ b σ') : P b (view σ') := by
  induction p generalizing σ with
  | ret a => obtain ⟨rfl, rfl⟩ := h; exact u
  | draw q f ih => obtain ⟨x, -, h⟩ := h; exact ih x (u x) h
  | ask x f ih => obtain ⟨y, σ₁, m, h⟩ := h; exact ih y (u.2 y _ (m.does ok) m.2.2) h
def Walk (ok : Vault G → Prop) (P : β → Prop) : Prog (Vault G) Vault.Reply β → Prop
  | .ret b => P b | .draw _ f => ∀ a, Walk ok P (f a) | .ask x f => ok x ∧ ∀ y, Walk ok P (f y)
theorem walk_true (p : Prog (Vault G) Vault.Reply β) : Walk (fun _ => True) (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw q f ih => exact ih
  | ask x f ih => exact ⟨trivial, ih⟩
theorem path_keep {ok P} {p : Prog (Vault G) Vault.Reply β} {b} (I : Mach G → Prop) (w : Walk ok P p)
    (step : ∀ x σ y σ', ok x → I σ → Step k g x σ y σ' → I σ') (i : I σ) (h : Path k g p σ b σ') : P b ∧ I σ' := by
  induction p generalizing σ with
  | ret a => obtain ⟨rfl, rfl⟩ := h; exact ⟨w, i⟩
  | draw q f ih => obtain ⟨x, -, h⟩ := h; exact ih x (w x) i h
  | ask x f ih => obtain ⟨y, σ₁, m, h⟩ := h; exact ih y (w.2 y) (step _ _ _ _ w.1 i m) h
theorem goods_of (walks : Walks) (shut : ShutStep) : Goods := fun G k g ok law => by
  refine ⟨fun x z y z' h m => ⟨path_runs ok (P := fun y σ' => Keep.Inv k g y.2 σ') ((walks G k g ok).2 x _ _ h.1 h.2.1) m, ?_⟩,
    fun pk x => ⟨(walks G k g ok).1 pk x, by simp [Excused, view, cl, clean, Log.Clash, begun], nofun, nofun, nofun⟩⟩
  exact (path_keep (fun σ => ¬ Excused (view σ) ∧ Clean (sh σ)) (walk_true _)
    (fun x σ y σ' _ i u => ⟨u.2.2, (shut G k g ok law x σ y σ' u i.2).1⟩) h.2 m).2

theorem made_early {z : St G} {l : Link G} {e} (hz : Good k g z) (m : l ∈ z.1.links) (a : l.runBelow = .inl e) :
    stat l ∈ origins z.1 ∧ Made k z.1 (view z.2) (stat l) := by
  have r := (hz.1.2 l m).2
  rw [a] at r
  have b : back l = l := by rw [back, r.2.1.2]
  have o : stat l ∈ origins z.1 := b ▸ List.mem_map_of_mem (f := fun l => stat (back l)) m
  exact ⟨o, (hz.1.1.made _ o).1⟩

section
variable {l l' : Link G}
theorem Like.trans {l'' : Link G} (h : Like l l') (u : Like l' l'') : Like l l'' :=
  ⟨u.t.trans h.t, u.parts.trans h.parts, u.rid.trans h.rid, u.dg.trans h.dg, u.nu.trans h.nu, u.audited.trans h.audited,
    u.n.trans h.n, u.start.trans h.start, u.tries.trans h.tries, u.short.trans h.short⟩
theorem moved_like {z z' : GameState G} (h : Like l l') : Like (Keep.moved l z z') (Keep.moved l' z z') := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  cases l; cases l'; dsimp only at *; subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem Batch.form {t : Task G} (b : Batch t) : ∃ S key K, t = .batch S key K := by
  cases t <;> first | exact ⟨_, _, _, rfl⟩ | cases b.2
end

theorem after_partners {t : Task G} {i j : Party G} (ok : t.afterCommit.Ok) (m : j ∈ t.afterCommit.partners i) : j ∈ t.partners i := by
  by_cases k0 : t.slots = 0
  · rwa [Task.after_plain k0] at m
  have := (mem_others_iff (l := { party := i, task := t.afterCommit, parts := [], runBelow := .inl 0, first := 0, keys := 0 }) ok).1 (Keep.partners_sub (l := { party := i, task := t.afterCommit, parts := [], runBelow := .inl 0, first := 0, keys := 0 }) ok m)
  simp only [Task.after_old, Task.after_new, Task.new_packed k0, notMem_empty, or_false] at this
  rw [Task.partners, if_pos (.inr k0)]
  exact (List.mem_erase_of_ne this.1).2 (List.mem_append_left _ (mem_olds.2 (t.holders_subset this.2)))

section
variable {a b c : HiddenStore G} {l : Link G}
theorem Later.refl (a : HiddenStore G) : Later g a a := ⟨List.prefix_rfl, List.prefix_rfl, fun _ m => m, fun _ _ m => m, fun _ _ _ _ m => m⟩
theorem Later.trans (h : Later g a b) (h' : Later g b c) : Later g a c := ⟨h.1.trans h'.1, h.2.trans h'.2, List.Subset.trans h.3 h'.3,
  fun _ _ m => h'.4 _ _ (h.4 _ _ m), fun _ _ _ _ m => h'.5 _ _ _ _ (h.5 _ _ _ _ m)⟩
variable (h : Later g a b)
include h
theorem Briefed.later {n w y x} (u : Briefed g a n w y x) : Briefed g b n w y x := u.imp fun _ v => ⟨h.stands _ _ _ _ v.1, v.2⟩
theorem Sealed.later {j y τ} (u : Sealed g a l j y τ) : Sealed g b l j y τ :=
  u.imp fun _ v => ⟨get_of_prefix h.pairs v.1, h.tagged v.2.1, v.2.2⟩
theorem Tagged.later {name y j τ} (u : Tagged g a l name y j τ) : Tagged g b l name y j τ := ⟨u.1, fun n => (u.2 n).later h⟩
theorem Piece.later {m f x} (u : Piece g a l m f x) : Piece g b l m f x := by
  cases f <;> try exact u
  · exact u.imp fun _ v => ⟨v.1, v.2.imp fun _ _ w => w.later h⟩
  · exact u.imp fun _ v => ⟨v.1, v.2.imp fun _ _ w => w.later h⟩
  · simp only [Piece] at u ⊢; split_ifs at u ⊢
    exacts [⟨u.1, u.2.imp fun _ _ w => w.later h⟩, u.imp fun _ _ w => w.later h, ⟨u.1, u.2.imp fun _ _ w => h.shows _ _ w⟩]
theorem Wrote.later {m p} (u : Wrote g a l m p) : Wrote g b l m p := ⟨u.1, fun x mx => by
  have := u.2 x mx; split_ifs at this ⊢
  exacts [this.later h, this]⟩
theorem Arced.later {n i j x} (u : Arced g a l n i j x) : Arced g b l n i j x := fun w e q => (u w e q).imp fun v r => ⟨by
  have := r.1; rcases e' : (l.streamId i j w q).input with _ | y <;> rw [e'] at this
  exacts [this, h.stands _ _ _ _ this], r.2⟩
theorem Arcs.later {named} (u : Arcs g a l named) : Arcs g b l named :=
  fun j m => (u j m).imp fun _ v => ⟨v.1, v.2.1.later h, v.2.2.later h⟩
theorem Diths.later {d} (u : Diths g a l d) : Diths g b l d := fun c m => (u c m).imp fun _ v => ⟨v.1, fun j => h.stands _ _ _ _ (v.2 j)⟩
theorem Armed.later (u : Armed a l) : Armed b l := ⟨fun c m => (u.1 c m).trans_le h.names.length_le, fun n =>
  ⟨fun j m => ((u.2 n).1 j m).trans_le h.names.length_le, fun j m c => ((u.2 n).2 j m c).imp fun _ => get_of_prefix h.pairs⟩⟩
end

variable (k g) in
def Tr (p : W G β) (s : Wires G) (σ : Mach G) (Q : Option β → Wires G → Mach G → Prop) : Prop :=
  ∀ b s' σ', Path k g (p s) σ (b, s') σ' → Q b s' σ'
variable (k g) in
def Sure (p : W G β) (s : Wires G) (σ : Mach G) (P : β → Mach G → Prop) : Prop :=
  Tr k g p s σ fun b s' σ' => ∃ a, b = some a ∧ s' = s ∧ P a σ'
variable {Q : Option β → Wires G → Mach G → Prop} {P : α → Mach G → Prop} {R : β → Mach G → Prop}
theorem Tr.mono {p : W G β} {Q'} (h : Tr k g p s σ Q) (u : ∀ b s σ, Q b s σ → Q' b s σ) : Tr k g p s σ Q' := fun _ _ _ m => u _ _ _ (h _ _ _ m)
theorem Sure.mono {p : W G α} {P'} (h : Sure k g p s σ P) (u : ∀ a σ, P a σ → P' a σ) : Sure k g p s σ P' :=
  Tr.mono h fun _ _ _ ⟨a, e, e', v⟩ => ⟨a, e, e', u _ _ v⟩
theorem tr_pure {b : β} (h : Q (some b) s σ) : Tr k g (pure b) s σ Q := fun _ _ _ ⟨e, e'⟩ => by cases e; exact e' ▸ h
theorem tr_fail (h : Q none s σ) : Tr k g (failure : W G β) s σ Q := fun _ _ _ ⟨e, e'⟩ => by cases e; exact e' ▸ h
theorem sure_pure {a : α} (h : P a σ) : Sure k g (pure a) s σ P := tr_pure ⟨a, rfl, rfl, h⟩
theorem tr_bind {p : W G α} {f : α → W G β} (h : Tr k g p s σ fun a s' σ' => a.elim (Q none s' σ') fun a => Tr k g (f a) s' σ' Q) :
    Tr k g (p >>= f) s σ Q := fun _ _ _ m => by
  obtain ⟨⟨a, s₁⟩, σ₁, u, v⟩ := path_bind m
  have := h _ _ _ u
  rcases a with _ | a
  · obtain ⟨e, e'⟩ := v; cases e; exact e' ▸ this
  · exact this _ _ _ v
theorem tr_then {p : W G α} {f : α → W G β} (h : Sure k g p s σ P) (u : ∀ a σ', P a σ' → Tr k g (f a) s σ' Q) :
    Tr k g (p >>= f) s σ Q := tr_bind (Tr.mono h fun _ _ _ ⟨_, e, e', v⟩ => by subst e e'; exact u _ _ v)
theorem sure_then {p : W G α} {f : α → W G β} (h : Sure k g p s σ P) (u : ∀ a σ', P a σ' → Sure k g (f a) s σ' R) :
    Sure k g (p >>= f) s σ R := tr_then h u
theorem sure_map {p : W G α} {f : α → β} (h : Sure k g p s σ fun a => R (f a)) : Sure k g (f <$> p) s σ R :=
  sure_then (f := fun a => pure (f a)) h fun _ _ r => sure_pure r
theorem tr_ite {c : Prop} [Decidable c] {p q : W G α} {f : α → W G β} (h : Sure k g (if c then p else q) s σ P)
    (u : ∀ a σ', P a σ' → Tr k g (f a) s σ' Q) : Tr k g (if c then p >>= f else q >>= f) s σ Q := by
  split_ifs at h ⊢ <;> exact tr_then h u
theorem tr_get {f : Wires G → W G β} (h : Tr k g (f s) s σ Q) : Tr k g (get >>= f) s σ Q := h
theorem tr_set {f : Unit → W G β} (h : Tr k g (f ()) s' σ Q) : Tr k g (set s' >>= f) s σ Q := h
theorem tr_modify {u : Wires G → Wires G} {f : Unit → W G β} (h : Tr k g (f ()) (u s) σ Q) : Tr k g (modify u >>= f) s σ Q := h
theorem tr_need {p : Prop} {f : Unit → W G β} (n : ¬ p → Q none s σ) (h : p → Tr k g (f ()) s σ Q) : Tr k g (need' p >>= f) s σ Q := by
  unfold need'; split_ifs with c
  exacts [h c, tr_fail (n c)]
theorem sure_down {x : Vault G} {P : x.Reply → Mach G → Prop} (h : ∀ y σ', Step k g x σ y σ' → P y σ') : Sure k g (down x) s σ P :=
  fun _ _ _ ⟨y, _, m, e, e'⟩ => by cases e; exact ⟨y, rfl, rfl, e' ▸ h y _ m⟩
variable (g) in
structure On (σ σ' : Mach G) : Prop where (z : σ'.1.1 = σ.1.1) (clean : Clean (sh σ')) (later : Later g (sh σ) (sh σ'))
theorem On.refl (h : Clean (sh σ)) : On g σ σ := ⟨rfl, h, .refl _⟩
theorem On.trans (h : On g σ σ') (h' : On g σ' σ'') : On g σ σ'' := ⟨h'.1.trans h.1, h'.2, h.3.trans h'.3⟩
theorem sure_mapM {f : ι → W G α} (R : HiddenStore G → ι → α → Prop) (mono : ∀ a b i x, Later g a b → R a i x → R b i x) (l : List ι)
    (c : Clean (sh σ)) (step : ∀ i ∈ l, ∀ σ', On g σ σ' → Sure k g (f i) s σ' fun x σ'' => On g σ' σ'' ∧ R (sh σ'') i x) :
    Sure k g (l.mapM f) s σ fun out σ' => On g σ σ' ∧ List.Forall₂ (R (sh σ')) l out := by
  induction l generalizing σ with
  | nil => exact sure_pure ⟨.refl c, .nil⟩
  | cons i l ih =>
    rw [List.mapM_cons]
    refine sure_then (step i (by simp) σ (.refl c)) fun a σ₁ r => sure_then (ih r.1.clean fun j m σ₂ o => step j (by simp [m]) σ₂ (r.1.trans o))
      fun out σ₂ v => sure_pure ⟨r.1.trans v.1, .cons (mono _ _ _ _ v.1.later r.2) v.2⟩
theorem sure_filterM {f : ι → W G Bool} (R : ι → Prop) (l : List ι) (c : Clean (sh σ))
    (step : ∀ i ∈ l, ∀ σ', On g σ σ' → Sure k g (f i) s σ' fun b σ'' => On g σ' σ'' ∧ (b = true → R i)) :
    Sure k g (l.filterM f) s σ fun out σ' => On g σ σ' ∧ ∀ i ∈ out, i ∈ l ∧ R i := by
  suffices u : ∀ rest acc σ₁, rest ⊆ l → On g σ σ₁ → (∀ i ∈ acc, i ∈ l ∧ R i) → Sure k g (List.filterAuxM f rest acc) s σ₁ fun out σ' =>
      On g σ σ' ∧ ∀ i ∈ out, i ∈ l ∧ R i by
    unfold List.filterM
    exact sure_then (u l [] σ (fun _ m => m) (.refl c) nofun) fun out _ r => sure_pure ⟨r.1, fun i m => r.2 i (by simpa using m)⟩
  intro rest; induction rest with
  | nil => exact fun acc σ₁ _ h a => sure_pure ⟨h, a⟩
  | cons i rest ih =>
    intro acc σ₁ e h a
    rw [List.filterAuxM]
    refine sure_then (step i (e (by simp)) σ₁ h) fun b σ₂ r => ih _ σ₂ (fun _ m => e (by simp [m])) (h.trans r.1) fun j m => ?_
    cases b
    · exact a j m
    · exact (List.mem_cons.1 m).elim (fun v => v ▸ ⟨e (by simp), r.2 rfl⟩) (a j)
end MoulinHelped.ByteBlame.Road

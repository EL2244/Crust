import MoulinHelped.Adaptive.OnBytes.Proof.LinkKeepPut
import MoulinHelped.Adaptive.OnBytes.Proof.LinkLaterCore
/-! # A walk through the wire that follows the links of the first replies -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Keep
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {α β ι : Type} {k : Kit G} {g : Fix'} {s : Wires G} {σ σ' : Mach G}

variable (k g) in
/-- As Runs, with no duty at an encapsulation and no excuse. -/
def Walks (P : β → Mach G → Prop) : Prog (Vault G) Vault.Reply β → Mach G → Prop
  | .ret b, σ => P b σ
  | .draw _ f, σ => ∀ b, Walks P (f b) σ
  | .ask x f, σ => ∀ y σ', Does k g x σ y σ' → Walks P (f y) σ'
theorem Runs.walks {P P' : β → Mach G → Prop} {p : Prog (Vault G) Vault.Reply β} (h : Runs k g P p σ) (h' : Walks k g P' p σ) :
    Runs k g (fun b σ => P b σ ∧ P' b σ) p σ := by
  induction p generalizing σ with
  | ret b => exact ⟨h, h'⟩
  | draw q f ih => exact fun b => ih b (h b) (h' b)
  | ask x f ih => exact ⟨h.1, fun y σ' d e => ih y (h.2 y σ' d e) (h' y σ' d)⟩
namespace Late
theorem walks_mono {P P' : β → Mach G → Prop} {p : Prog (Vault G) Vault.Reply β} (h : Walks k g P p σ) (u : ∀ b σ, P b σ → P' b σ) :
    Walks k g P' p σ := by
  induction p generalizing σ with
  | ret b => exact u _ _ h
  | draw q f ih => exact fun b => ih b (h b)
  | ask x f ih => exact fun y σ' d => ih y (h y σ' d)
theorem walks_bind {P : β → Mach G → Prop} {p : Prog (Vault G) Vault.Reply α} {f : α → Prog (Vault G) Vault.Reply β}
    (h : Walks k g (fun a σ' => Walks k g P (f a) σ') p σ) : Walks k g P (p.bind f) σ := by
  induction p generalizing σ with
  | ret b => exact h
  | draw q f ih => exact fun b => ih b (h b)
  | ask x f ih => exact fun y σ' d => ih y (h y σ' d)
/-- What Lat reads of the watch. -/
def mu (σ : Mach G) := (σ.2.firsts, σ.2.seconds, σ.2.wides, σ.2.seals, σ.2.pads)
theorem lat_congr {s' : Wires G} (t : Lat s σ) (e : mu σ' = mu σ) (l : s'.links = s.links := by rfl) (r : s'.rounds = s.rounds := by rfl) : Lat s' σ' := by
  simp only [mu, Prod.mk.injEq] at e
  unfold Lat Watch.Later at *
  rw [l, r, e.1, e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2]; exact t
theorem does_mu {x : Vault G} {y} (d : Does k g x σ y σ') (n : ∀ l r p, x ≠ .step l r p := by simp)
    (n' : ∀ l c ts m, x ≠ .fastSign l c ts m := by simp) (n'' : ∀ l, x ≠ .owed l := by simp) : mu σ' = mu σ := by
  unfold mu; rw [d.2]
  cases x with
  | step l r p => exact (n _ _ _ rfl).elim
  | fastSign l c ts m => exact (n' _ _ _ _ rfl).elim
  | owed l => exact (n'' _ rfl).elim
  | sec x _ => cases x <;> rfl
  | _ => rfl
def Soft : Vault G → Prop | .ora _ | .count | .look | .audit .. | .sec .. | .peek .. => True | _ => False
theorem does_core {x : Vault G} {y} (d : Does k g x σ y σ') (x0 : Soft x) : σ'.1.1 = σ.1.1 := by
  have := d.1
  cases x <;> first | exact x0.elim | exact congrArg (·.1) this | exact congrArg (·.1) this.1 | exact this.1
/-- The steps and the watch stand still. -/
def Alike (σ σ' : Mach G) : Prop := σ'.1.1 = σ.1.1 ∧ mu σ' = mu σ
theorem Alike.trans {σ'' : Mach G} (a : Alike σ σ') (b : Alike σ' σ'') : Alike σ σ'' := ⟨b.1.trans a.1, b.2.trans a.2⟩
variable (k g) in
/-- The program changes neither the wire nor the steps nor the watch, and its result meets P. -/
def Hush (p : W G β) (P : β → Prop := fun _ => True) : Prop :=
  ∀ s σ, Walks k g (fun (y : Option β × Wires G) σ' => y.2 = s ∧ Alike σ σ' ∧ ∀ b ∈ y.1, P b) (p s) σ
theorem hush_with {b : β} {P : β → Prop} (h : P b) : Hush k g (pure b) P := fun _ _ => ⟨rfl, ⟨rfl, rfl⟩, fun _ e => by cases e; exact h⟩
theorem hush_pure {b : β} : Hush k g (pure b) := hush_with trivial
theorem hush_fail {P : β → Prop} : Hush k g (failure : W G β) P := fun _ _ => ⟨rfl, ⟨rfl, rfl⟩, nofun⟩
theorem hush_bind {p : W G α} {f : α → W G β} {P : β → Prop} (h : Hush k g p) (u : ∀ a, Hush k g (f a) P) : Hush k g (p >>= f) P :=
  fun s σ => walks_bind (walks_mono (h s σ) fun y σ' r => by
    rcases y with ⟨_ | a, s'⟩ <;> obtain ⟨rfl, r, -⟩ := r
    exacts [⟨rfl, r, nofun⟩, walks_mono (u a _ σ') fun _ _ v => ⟨v.1, r.trans v.2.1, v.2.2⟩])
theorem hush_map {p : W G α} {f : α → β} (h : Hush k g p) : Hush k g (f <$> p) := hush_bind (f := fun a => pure (f a)) h fun _ => hush_pure
theorem hush_soft {x : Vault G} (x0 : Soft x) : Hush k g (down x) := fun _ _ _ _ d =>
  ⟨rfl, ⟨does_core d x0, does_mu d (fun _ _ _ e => by subst e; exact x0) (fun _ _ _ _ e => by subst e; exact x0) fun _ e => by subst e; exact x0⟩,
    fun _ _ => trivial⟩
theorem hush_down {x : SecretCall G} {ok} : Hush k g (down (.sec x ok)) := hush_soft trivial
theorem hush_need {p : Prop} : Hush k g (need' p : W G Unit) := by unfold need'; split_ifs; exacts [hush_pure, hush_fail]
theorem hush_mapM {f : ι → W G α} (h : ∀ i, Hush k g (f i)) (l : List ι) : Hush k g (l.mapM f) := by
  induction l with
  | nil => exact hush_pure
  | cons i l ih => rw [List.mapM_cons]; exact hush_bind (h i) fun _ => hush_bind ih fun _ => hush_pure
theorem hush_filterM {f : ι → W G Bool} (h : ∀ i, Hush k g (f i)) (l : List ι) : Hush k g (l.filterM f) := by
  have u (l acc) : Hush k g (List.filterAuxM f l acc) := by
    induction l generalizing acc with
    | nil => exact hush_pure
    | cons i l ih => rw [List.filterAuxM]; exact hush_bind (h i) fun _ => ih _
  unfold List.filterM; exact hush_bind (u _ _) fun _ => hush_pure
theorem hush_ite {c : Prop} [Decidable c] {p q : W G β} {P : β → Prop} (h : c → Hush k g p P) (h' : ¬ c → Hush k g q P) : Hush k g (if c then p else q) P := by
  split_ifs with u; exacts [h u, h' u]
theorem Hush.mono {p : W G β} {P P' : β → Prop} (h : Hush k g p P) (u : ∀ b, P b → P' b) : Hush k g p P' :=
  fun s σ => walks_mono (h s σ) fun _ _ r => ⟨r.1, r.2.1, fun b m => u b (r.2.2 b m)⟩
theorem hush_hash (w p) : Hush k g (Hash w p) := hush_down
variable (l : Link G)
theorem hush_entry (b f) : Hush k g (l.entry b f) := by
  cases f <;> simp only [Link.entry] <;> try exact hush_pure
  split
  exacts [hush_map (hush_mapM (fun _ => by exact hush_down) _), hush_map (hush_mapM (fun _ => by exact hush_down) _), hush_soft trivial]
theorem hush_message (b) : Hush k g (l.message b) := by
  refine hush_map (hush_mapM (fun f => hush_bind (hush_entry l b f) fun x => ?_) _)
  dsimp only
  split
  exacts [hush_map (hush_mapM (fun _ => by exact hush_down) _), hush_map (hush_mapM (fun _ => by exact hush_down) _), hush_pure]
theorem hush_spoiled (x) : Hush k g (l.spoiled x) := by
  refine hush_map (hush_filterM (fun ⟨⟨f, j⟩, y⟩ => ?_) _)
  dsimp only
  split
  exacts [hush_map hush_down, hush_map hush_down, hush_pure]
theorem hush_join {c : Prop} [Decidable c] {p q : W G α} {f : α → W G β} {P : β → Prop} (h : Hush k g p) (h' : Hush k g q) (u : ∀ a, Hush k g (f a) P) :
    Hush k g (if c then p >>= f else q >>= f) P := hush_ite (fun _ => hush_bind h u) fun _ => hush_bind h' u
theorem hush_keyed (x s) : Hush k g (l.keyed k x s) fun l' => ∃ keys runs apart, l' = { l with keys := keys, runs := runs, apart := apart } := by
  unfold Link.keyed
  exact hush_join hush_pure (hush_hash _ _) fun y => hush_bind hush_need fun _ =>
    hush_bind (hush_mapM (fun ⟨⟨_, j⟩, ct⟩ => by exact hush_bind hush_need fun _ => hush_map hush_down) _) fun got =>
    hush_bind (hush_mapM (fun _ => by exact hush_map hush_down) _) fun runs => hush_with ⟨_, _, _, rfl⟩
theorem hush_keyHash (key) : Hush k g (keyHash (G := G) key) :=
  hush_bind (hush_soft trivial) fun _ => hush_bind (hush_hash _ _) fun _ => hush_hash _ _

variable (k g) in
/-- The program ends, or fails, with Lat. -/
def Wk (p : W G β) (s : Wires G) (σ : Mach G) : Prop := Walks k g (fun (y : Option β × Wires G) σ' => Lat y.2 σ') (p s) σ
theorem wk_end {p : W G β} {P} (h : Hush k g p P) (t : Lat s σ) : Wk k g p s σ := walks_mono (h s σ) fun _ _ r => r.1 ▸ lat_congr t r.2.1.2
theorem wk_hush {p : W G α} {f : α → W G β} {P} (h : Hush k g p P) (t : Lat s σ) (u : ∀ a σ', Alike σ σ' → P a → Wk k g (f a) s σ') :
    Wk k g (p >>= f) s σ := walks_bind (walks_mono (h s σ) fun y σ' r => by
  rcases y with ⟨_ | a, s'⟩ <;> obtain ⟨rfl, r, v⟩ := r
  exacts [lat_congr t r.2, u a σ' r (v a rfl)])
theorem wk_join {c : Prop} [Decidable c] {p q : W G α} {f : α → W G β} {P} (h : Hush k g (if c then p else q) P) (t : Lat s σ)
    (u : ∀ a σ', Alike σ σ' → P a → Wk k g (f a) s σ') : Wk k g (if c then p >>= f else q >>= f) s σ := by
  split_ifs at h ⊢ <;> exact wk_hush h t u
theorem wk_need {p : Prop} {f : Unit → W G β} (t : Lat s σ) (h : p → Wk k g (f ()) s σ) : Wk k g (need' p >>= f) s σ := by
  unfold need'; split_ifs with c
  exacts [h c, t]
theorem wk_down {x : Vault G} {f : x.Reply → W G β} (h : ∀ y σ', Does k g x σ y σ' → Wk k g (f y) s σ') : Wk k g (down x >>= f) s σ := h
theorem wk_get {f : Wires G → W G β} (h : Wk k g (f s) s σ) : Wk k g (get >>= f) s σ := h
theorem wk_set {s' : Wires G} {f : Unit → W G β} (h : Wk k g (f ()) s' σ) : Wk k g (set s' >>= f) s σ := h
theorem wk_modify {u : Wires G → Wires G} {f : Unit → W G β} (h : Wk k g (f ()) (u s) σ) : Wk k g (modify u >>= f) s σ := h
theorem wk_fail (t : Lat s σ) : Wk k g (failure : W G β) s σ := t
theorem wk_put {c y} (t : ∀ b op, Lat { s with links := s.links.set c { l with last := b, isOpen := op } } σ) : Wk k g (l.put c y) s σ := by
  cases y with
  | sent b => exact wk_modify (wk_end (hush_message _ _) (t ..))
  | _ => exact wk_modify (wk_end hush_pure (t l.last false))
end Late
end MoulinHelped.Adaptive.OnBytes.Linking.Keep

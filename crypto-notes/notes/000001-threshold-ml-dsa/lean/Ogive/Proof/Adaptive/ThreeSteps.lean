import Ogive.Proof.Adaptive.Keepers
/-! # Three signers: the steps of one party in two settings -/
noncomputable section
namespace Ogive.Three.Adaptive
open Classical Finset Function Common Common.Hop Ogive.Adaptive
variable {Γ : Setting} {j : Γ.Party} {α β : Type}

def stageTo (j : Γ.Party) (st : Stage Γ) : Stage (Γ.beside j) := ⟨st.places, st.kit, st.o⟩
def phaseTo (j : Γ.Party) : Phase Γ → Phase (Γ.beside j)
  | .listed => .listed | .scored a b c d st => .scored a b c d (stageTo j st) | .released a b => .released a b
/-- The values x of the groups of u are those that the static game reads under x'. -/
def Matches (g' : Table .three (Γ.beside j)) (pid : Hash) (S : Seats Γ) (x : Named Γ) (x' : Named (Γ.beside j)) : Prop :=
  ∀ n < 4096, ∀ c, Γ.u ∈ S.group c → eval g' (mask pid S x' n c) = x.mask n c ∧ eval g' (piece pid S x' n c) = x.piece n c
def KitRel (g' : Table .three (Γ.beside j)) (pid : Hash) (S : Seats Γ) (x : Kits Γ) (x' : Kits (Γ.beside j)) : Prop :=
  x' = ⟨x.count, x.next, x'.named⟩ ∧ x.count ≤ 4096 ∧ Matches g' pid S x.named x'.named
def AfterRel (j : Γ.Party) (y : After Γ) (y' : After (Γ.beside j)) : Prop :=
  y' = ⟨y.pb, phaseTo j y.phase⟩ ∧ ∀ a b c d st, y.phase = .scored a b c d st → st.kit + st.places.length ≤ 4096
abbrev Alike (g' : Table .three (Γ.beside j)) (k : Keeper Γ) (k' : Keeper (Γ.beside j)) : Prop := Sim (KitRel g') (AfterRel j) k k'

theorem own_iff {S : Seats Γ} {p : Fin 3} {u : Γ.Party} (h : Seated .three S) (e : S p = u) (c : Fin 3) : u ∈ S.group c ↔ c ≠ p + 1 := by
  have k : ∀ p c : Fin 3, (p = c ∨ p = c + 1) ↔ c ≠ p + 1 := by decide
  rw [← k, ← e]
  refine ⟨fun m => ?_, fun m => mem_group (f := .three) m⟩
  obtain ⟨l, hl, e'⟩ := mem_image.1 m
  exact StrictMono.injective h e' ▸ (mem_filter.1 hl).2
theorem last_eq {S : Seats Γ} {p : Fin 3} (h : Seated .three S) (e : S p = Γ.u) : last S = p + 1 := by
  simp only [last, Hidden, own_iff h e, not_not]
  clear e; revert p; decide
theorem triple_eq {s s' : Γ.Party → Pair} (hs : ∀ v ≠ Γ.u, s v = s' v) {S : Seats Γ} {p c : Fin 3} (h : Seated .three S) (e : S p = Γ.u) (m : c ≠ p + 1) :
    triple s S c = triple (Γ := Γ.beside j) s' S c := by
  have k : ∀ p c : Fin 3, c ≠ p + 1 → c + 2 ≠ p := by decide
  unfold triple
  rw [hs _ fun x => k p c m (StrictMono.injective h (x.trans e.symm))]
  exact congrArg _ (sum_congr rfl fun v hv => hs v fun x => mem_compl.1 hv (mem_image.2 ⟨p, mem_univ _, e.trans x.symm⟩))

variable {g : Table .three Γ} {g' : Table .three (Γ.beside j)}
theorem tw_own [Zero α] {p : Fin 3} {x : Fin 3 → Code Γ α} {x' : Fin 3 → Code (Γ.beside j) α} (h : ∀ c ≠ p + 1, Tw g g' (x c) (x' c) Eq) :
    Tw g g' (own p x) (own p x') Eq := Tw.each fun c => Tw.ite Iff.rfl (fun _ => Tw.pure rfl) (h c)
theorem tw_staged [Zero α] {l : List β} {x : Fin 64 → β → Code Γ α} {x' : Fin 64 → β → Code (Γ.beside j) α}
    (h : ∀ m y, m.val < l.length → Tw g g' (x m y) (x' m y) Eq) : Tw g g' (staged l x) (staged l x') Eq :=
  Tw.each fun m => Tw.elim' _ (Tw.pure rfl) fun y e => h m y (List.getElem?_eq_some_iff.1 e).1
section Pool
variable {pid : Hash} {P : Pool Γ} {y : Named (Γ.beside j)}
  (e : PoolRel (KitRel g') pid P (poolTo j P (⟨P.more.count, P.more.next, y⟩ : Kits (Γ.beside j))))
include e
theorem mine_of {c : Fin 3} (m : c ≠ P.p + 1) : Γ.u ∈ P.S.group c := (own_iff e.2.2.1 e.2.1 c).2 m
theorem tw_mask {n : ℕ} (hn : n < 4096) {c : Fin 3} (m : c ≠ P.p + 1) :
    Tw g g' (mask pid P.S P.more.named n c) (mask (Γ := Γ.beside j) pid P.S y n c) Eq := by
  refine Eq.trans ?_ (e.2.2.2.2.2 n hn c (mine_of e m)).1.symm
  rw [mask, if_neg (show ¬ Hidden P.S c from not_not.2 (mine_of e m))]; rfl
theorem tw_piece {n : ℕ} (hn : n < 4096) {c : Fin 3} (m : c ≠ P.p + 1) :
    Tw g g' (piece pid P.S P.more.named n c) (piece (Γ := Γ.beside j) pid P.S y n c) Eq := by
  refine Eq.trans ?_ (e.2.2.2.2.2 n hn c (mine_of e m)).2.symm
  rw [piece, last_eq e.2.2.1 e.2.1, if_neg m, loose, if_neg (show ¬ Hidden P.S c from not_not.2 (mine_of e m))]; rfl
theorem tw_pieces {st : Stage Γ} (hs : st.kit + st.places.length ≤ 4096) :
    Tw g g' (pieces pid P st) (pieces pid (poolTo j P ⟨P.more.count, P.more.next, y⟩) (stageTo j st)) Eq :=
  tw_own fun _ m => tw_staged fun _ _ l => tw_piece e (by omega) m
variable (a : Agree j g g')
include a
theorem tw_claim {st : Stage Γ} (hs : st.kit + st.places.length ≤ 4096) (d told claimed n) :
    TwO g g' (claim pid P d st told claimed n) (claim pid (poolTo j P ⟨P.more.count, P.more.next, y⟩) d (stageTo j st) told claimed n) Eq :=
  TwO.test Iff.rfl fun _ => TwO.next (TwO.up (tw_pieces e hs)) fun _ => TwO.up (a.onH (.claim d _ n claimed _))
theorem tw_veils (d₂ places kit) {c : Fin 3} (m : c ≠ P.p + 1) :
    Tw g g' (veils pid P d₂ places kit c) (veils pid (poolTo j P ⟨P.more.count, P.more.next, y⟩) d₂ places kit c) Eq :=
  tw_staged fun n x _ => a.onStream pid P.S c (mine_of e m) (.veil d₂ x.1 (kit + n))
theorem tw_count (A) {s s' : Γ.Party → Pair} (hs : ∀ v ≠ Γ.u, s v = s' v) (x c) {b : Fin 3} (m : b ≠ P.p + 1) :
    Tw g g' (count A s P.S x c b) (count (Γ := Γ.beside j) A s' P.S x c b) Eq :=
  Tw.next (tw_nonce a A x.pid (mine_of e m) _ _) fun _ => Tw.next (a.onStream x.pid P.S b (mine_of e m) (.noise x.toss x.j)) fun _ =>
    Tw.pure (by rw [triple_eq hs e.2.2.1 e.2.1 m])
end Pool
theorem kit_cases {pid} {P : Pool Γ} {P'} (e : PoolRel (KitRel g') pid P P') : ∃ y, P' = poolTo j P ⟨P.more.count, P.more.next, y⟩ :=
  ⟨_, e.1.trans (congrArg _ e.2.2.2.1)⟩

variable (a : Agree j g g') {k : Keeper Γ} {k' : Keeper (Γ.beside j)} (h : Alike g' k k') (A : Mat) (t : Vec 6 Fq) {s s' : Γ.Party → Pair}
include a
theorem tw_enter (d₁) {l : Listed (After Γ)} {P : Pool Γ} {y} (e : PoolRel (KitRel g') l.pid P (poolTo j P ⟨P.more.count, P.more.next, y⟩))
    (hl : ∀ a b c d st, l.more.phase = .scored a b c d st → st.kit + st.places.length ≤ 4096) (r : Request Γ) :
    TwO g g' (enter d₁ l P r) (enter d₁ ⟨l.pid, l.mu, l.places, l.more.pb, phaseTo j l.more.phase⟩ (poolTo j P ⟨P.more.count, P.more.next, y⟩) (r.recast j)) Eq := by
  obtain ⟨pid, mu, places, pb, ph⟩ := l
  cases r <;> cases ph <;> try exact TwO.fail
  · exact TwO.next (TwO.up (tw_own fun c m => tw_halves a _ (mine_of e m) d₁)) fun _ => TwO.test Iff.rfl fun _ =>
      TwO.next (TwO.up (a.onH (.opened d₁ _))) fun _ => TwO.pure rfl
  · exact TwO.next (tw_claim e a (hl _ _ _ _ _ rfl) _ _ _ _) fun _ => TwO.pure rfl
include h
theorem tw_list (pk) (r : Ask .three Γ) :
    TwO g g' (list k pk r) (list k' pk (r.recast j)) fun y y' => y.1 = y'.1 ∧ y.2.1 = y'.2.1 ∧ Alike g' y.2.2 y'.2.2 := by
  refine TwO.bind (Ogive.Adaptive.tw_list a h pk r (fun _ _ _ _ _ => Iff.rfl) fun d => ⟨rfl, nofun⟩) ?_
  rintro ⟨d₁, P, k₁⟩ ⟨_, P', k₁'⟩ ⟨rfl, e, h₁⟩
  obtain ⟨y, rfl⟩ := kit_cases e
  exact TwO.next (TwO.up (tw_own fun c m => tw_halfOf a _ (mine_of e m) d₁ _)) fun _ => TwO.pure ⟨rfl, rfl, h₁⟩
theorem tw_score (hs : ∀ v ≠ Γ.u, s v = s' v) (d₁) (r : Request Γ) :
    Tw g g' (score A t s k d₁ r) (score A t s' k' d₁ (r.recast j)) fun y y' => y.1 = y'.1 ∧ Alike g' y.2 y'.2 := by
  refine Tw.orElse (h.close _) (TwO.bind (TwO.need (h.lists d₁)) fun l l' el => ?_)
  obtain ⟨_, rfl, rfl, hl⟩ := el.cases
  refine TwO.bind (TwO.need (h.pools l.pid)) fun P P' e => ?_
  obtain ⟨y, rfl⟩ := kit_cases e
  refine TwO.next (tw_enter a d₁ e hl r) ?_
  rintro ⟨n, kit, coin, d₂, d, done⟩
  refine TwO.test Iff.rfl fun c => TwO.up (Tw.next (a.onH (.asked l.more.pb r)) fun pb => Tw.bind (R := fun x y => x = y ∧ x.length ≤ n)
    ⟨tw_picks a A t d₁ l _ coin done n, ?_⟩ ?_)
  · rw [eval_picks]; exact (List.length_filterMap_le ..).trans (List.length_range' ..).le
  rintro places _ ⟨rfl, hp⟩
  have top : kit + places.length ≤ 4096 := by have := c.2.2.2; have := e.2.2.2.2.1; omega
  have k₀ : ∀ p : Fin 3, p ≠ p + 1 ∧ p + 2 ≠ p + 1 := by decide
  refine Tw.next (a.onH (.stage d n kit _)) fun d' => Tw.next (tw_own fun b m => tw_staged fun i x l =>
      Tw.next (tw_mask e (by omega) m) fun _ => Tw.next (tw_count e a A hs _ _ m) fun _ => Tw.pure rfl) fun o =>
    Tw.next (tw_own fun b m => a.onStream _ P.S b (mine_of e m) (.stage d')) fun x => Tw.next (tw_veils e a _ _ _ (k₀ _).1) fun _ =>
    Tw.next (tw_veils e a _ _ _ (k₀ _).2) fun _ => Tw.next (tw_pieces (st := ⟨places, kit, o⟩) e top) fun _ => Tw.pure ⟨rfl, ?_⟩
  have h₁ := h.setPool (pid := l.pid) (P := { P with more.next := kit + places.length })
    (P' := poolTo j P ⟨P.more.count, kit + places.length, y⟩) ⟨rfl, e.2.1, e.2.2.1, rfl, e.2.2.2.2⟩
  exact h₁.setList d₁ (l := some { l with more := ⟨pb, .scored coin d₂ d' (done + n) ⟨places, kit, o⟩⟩ })
    (l' := some ⟨l.pid, l.mu, l.places, pb, .scored coin d₂ d' (done + n) ⟨places, kit, o⟩⟩) (.some ⟨rfl, rfl, by rintro _ _ _ _ _ ⟨⟩; exact top⟩)
theorem tw_release (hs : ∀ v ≠ Γ.u, s v = s' v) (d₁ n told) :
    Tw g g' (release A s Γ.u k d₁ n told) (release (Γ := Γ.beside j) A s' Γ.u k' d₁ n told) fun y y' => y.1 = y'.1 ∧ Alike g' y.2 y'.2 := by
  refine Tw.orElse (h.close _) (TwO.bind (TwO.need (h.lists d₁)) fun l l' el => ?_)
  obtain ⟨_, rfl, rfl, hl⟩ := el.cases
  refine TwO.bind (TwO.need (h.pools l.pid)) fun P P' e => ?_
  obtain ⟨y, rfl⟩ := kit_cases e
  obtain ⟨pid, mu, places, pb, _ | ⟨coin, d₂, d, done, st⟩ | _⟩ := l
  · exact TwO.fail
  swap; · exact TwO.fail
  refine TwO.test Iff.rfl fun _ => TwO.next (TwO.need (rel_eq.2 rfl)) ?_
  rintro ⟨called, x, pk⟩
  have k₀ : ∀ l p : Fin 3, l ≠ p → l + 1 ≠ p + 1 := by decide
  refine TwO.next (tw_claim e a (hl _ _ _ _ _ rfl) _ _ _ _) fun d' => TwO.up (Tw.next (a.onH (.call d' n)) fun lb =>
    Tw.next (a.onH (.asked pb (.release n told))) fun pb' =>
    Tw.next (Tw.next (a.onF (.seal _ _ lb) (.inl e.2.1)) fun _ => Tw.next (a.onF (.seal _ _ lb) (.inl e.2.1)) fun _ => Tw.pure rfl) fun sealed =>
    Tw.next (tw_own fun b m => Tw.onto (tw_nonce a A x.pid (mine_of e m) _ _) fun _ => by rw [triple_eq hs e.2.2.1 e.2.1 m]; rfl) fun z =>
    Tw.next (a.onF (.common (univ.image P.S) pid) (mem_image.2 ⟨P.p, mem_univ _, e.2.1⟩)) fun _ => Tw.next (a.onH (.blind _ lb)) fun _ =>
    Tw.next (a.onH (.mask pb' Γ.u sealed)) fun _ => Tw.next (Tw.each fun l => Tw.ite Iff.rfl (fun _ => Tw.pure rfl) fun m =>
      Tw.next (a.onF (.seal _ _ lb) (.inr e.2.1)) fun _ => Tw.next (a.onStream pid P.S (l + 1) (mine_of e (k₀ _ _ m)) (.cover lb)) fun _ => Tw.pure rfl)
      fun _ => Tw.pure ⟨rfl, h.setList _ (.some ⟨rfl, rfl, nofun⟩)⟩)
omit a in
theorem tw_reclaim (d₁ value) : (reclaim k d₁ value).1 = (reclaim k' d₁ value).1 ∧ Alike g' (reclaim k d₁ value).2 (reclaim k' d₁ value).2 := by
  unfold reclaim
  have := h.lists d₁
  generalize k.lists d₁ = x, k'.lists d₁ = x' at this
  cases this with
  | none => exact ⟨rfl, h.close _⟩
  | some el =>
    obtain ⟨_, rfl, rfl, -⟩ := el.cases
    rename_i l
    obtain ⟨pid, mu, places, pb, _ | _ | _⟩ := l
    · exact ⟨rfl, h.close _⟩
    · exact ⟨rfl, h.close _⟩
    · simp only [phaseTo]; split_ifs; exacts [⟨rfl, (h.close _).release _⟩, ⟨rfl, h.close _⟩]
end Ogive.Three.Adaptive

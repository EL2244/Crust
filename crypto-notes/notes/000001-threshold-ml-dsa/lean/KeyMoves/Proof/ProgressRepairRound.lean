import KeyMoves.Proof.ProgressRepairAsk
import KeyMoves.Proof.ProgressRepairLater
import KeyMoves.Proof.LeadDecode

/-! # One round of requests -/
noncomputable section
namespace KeyMoves
open Finset Function Common Classical
variable {T : Sorts} {D : Design T} {C : Picks T} {k : ℕ → T.V} {e₁ e₂ e₃ : ℝ} {t : Pos T → Val T} {st s s' s₀ : State T} {base : List (State T)}
  {p j u g q n : ℕ} {K : Com T} {G X Q : Finset ℕ} {names : ℕ → List T.Name} {sh : Sheet T} {r : Run T} {low : T.A → Cell T} {M : T.A → T.A → Cell T}

/-- The good places sit at their lines and have taken genesis with the key `g`. -/
def Attends (D : Design T) (K : Com T) (G : Finset ℕ) (g : ℕ) (s : State T) : Prop := ∀ j ∈ G, ∃ x, s.Member D (K.owner j) K j x ∧ x.key = g
theorem Attends.kept (h : Attends D K G g s) (a : ∀ j ∈ G, Kept (K.owner j) none s s') : Attends D K G g s' :=
  fun j hj => let ⟨x, m, e⟩ := h j hj; ⟨x, (a j hj).member m, e⟩
theorem Stores.kept {R} (h : Stores s K R j) (a : Kept (K.owner j) none s s') : Stores s' K R j := by
  obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 h; exact Option.isSome_iff_exists.2 ⟨x, a.rows _ _ e⟩

theorem exchanges_file (hH : Injective D.H) (m : Attends D K G g s₀) {l : List (ℕ × ℕ)} (hl : ∀ z ∈ l, z.1 ∈ G ∧ z.2 ∈ G ∧ z.1 ≠ z.2)
    (h : Along D C t base k s) (a : ∀ p, Kept p none s₀ s) (e : Leads (On t) (l.foldlM (fun st z => exchange D K (names z.1) st z) s) s') : Along D C t base k s' ∧
      (∀ p, Kept p none s₀ s') ∧ (∀ p, (s.place p).claims ⊆ (s'.place p).claims) ∧
      ∀ u ∈ G, ∀ j, Filed D K (names u) g s₀ s u j ∨ (u, j) ∈ l → Filed D K (names u) g s₀ s' u j := by
  induction l generalizing s with
  | nil => cases e; exact ⟨h, a, fun _ => List.Subset.refl _, fun u _ j c => c.resolve_right nofun⟩
  | cons z l ih =>
    obtain ⟨x, y⟩ := z
    rw [List.foldlM_cons, leads_bind] at e
    obtain ⟨s₁, e₁, e⟩ := e
    obtain ⟨hx, hy, ne⟩ := hl _ (.head _)
    obtain ⟨_, mx, -⟩ := m x hx; obtain ⟨_, my, rfl⟩ := m y hy
    obtain ⟨h₁, a₁, claims, cells, filed⟩ := exchange_files hH h ((a _).member mx) ((a _).member my) ne e₁
    obtain ⟨h', a', more, all⟩ := ih (fun z hz => hl z (.tail _ hz)) h₁ (fun p => (a p).trans (a₁ p)) e
    refine ⟨h', a', fun p => List.Subset.trans (claims p) (more p), fun u hu j c => all u hu j ?_⟩
    by_cases same : (u, j) = (x, y)
    · cases same; exact .inl fun R v row sh e => filed R v row sh ((a _).rows _ _ e)
    refine c.imp (fun c R v row sh e => ⟨claims _ (c R v row sh e).1, fun hR => (cells _ _ _ ?_).trans ((c R v row sh e).2 hR)⟩)
      fun c => (List.mem_cons.1 c).resolve_left same
    obtain ⟨_, mu, -⟩ := m u hu
    by_contra no
    obtain ⟨one, rfl⟩ : K.owner u = K.owner x ∧ j = y := by simpa using no
    rw [one] at mu
    exact same (by rw [(mu.toSits.unique mx.toSits).2])

/-- One try of a place to form its row. -/
abbrev mendTurn (D : Design T) (K : Com T) (sh : Sheet T) (s : State T) (z : ℕ × List ℕ) : Tab T (State T) :=
  attempt s (mend D s (K.owner z.1) sh (claimed D K sh s z.1) z.2.toFinset)
/-- Claims and cells are the same. -/
def SameFiles (s s' : State T) : Prop := ∀ p, (s'.place p).claims = (s.place p).claims ∧ (s'.place p).cells = (s.place p).cells
theorem mendTurn_stores (hH : Injective D.H) (h : Along D C t base k s) {z} (e : Leads (On t) (mendTurn D K sh s z) s') : Along D C t base k s' ∧
    (∀ p, Kept p none s s') ∧ SameFiles s s' ∧
      ((val t (mend D s (K.owner z.1) sh (claimed D K sh s z.1) z.2.toFinset)).isSome → Stores s' K (D.H (.sheet sh)) z.1) := by
  obtain ⟨⟨h', a⟩, ⟨v, rfl⟩ | ⟨o, v⟩⟩ := h.attempt hH (.mend (K.owner z.1) sh (claimed D K sh s z.1) z.2.toFinset) rfl e
  · exact ⟨h', a, fun _ => ⟨rfl, rfl⟩, fun c => by rw [show val t (mend ..) = none from v] at c; cases c⟩
  refine ⟨h', a, ?_⟩
  cases Did.of_val v with | mend _ _ _ _ _ _ free =>
  exact ⟨fun p => ⟨put_keep (·.claims) rfl, put_keep (·.cells) rfl⟩, fun _ => by simp [Stores, State.withRow, List.lookup_append, free]⟩
theorem mendTurns_store (hH : Injective D.H) {U : ℕ × List ℕ → Prop} (ripe : ∀ s z, U z → Along D C t base k s → (∀ p, Kept p none s₀ s) → SameFiles s₀ s →
      Stores s K (D.H (.sheet sh)) z.1 ∨ (val t (mend D s (K.owner z.1) sh (claimed D K sh s z.1) z.2.toFinset)).isSome) {l : List (ℕ × List ℕ)}
    (h : Along D C t base k s) (a : ∀ p, Kept p none s₀ s) (b : SameFiles s₀ s) (e : Leads (On t) (l.foldlM (mendTurn D K sh) s) s') :
    Along D C t base k s' ∧ (∀ p, Kept p none s s') ∧ SameFiles s₀ s' ∧ ∀ z ∈ l, U z → Stores s' K (D.H (.sheet sh)) z.1 := by
  induction l generalizing s with
  | nil => cases e; exact ⟨h, fun _ => .refl, b, nofun⟩
  | cons x l ih =>
    rw [List.foldlM_cons, leads_bind] at e
    obtain ⟨s₁, e₁, e⟩ := e
    obtain ⟨h₁, a₁, b₁, now⟩ := mendTurn_stores hH h e₁
    obtain ⟨h', a', b', all⟩ := ih h₁ (fun p => (a p).trans (a₁ p)) (fun p => ⟨(b₁ p).1.trans (b p).1, (b₁ p).2.trans (b p).2⟩) e
    refine ⟨h', fun p => (a₁ p).trans (a' p), b', fun u hu c => (List.mem_cons.1 hu).elim (fun e => ?_) fun hu => all u hu c⟩
    subst e
    exact ((ripe s u c h a b).elim (·.kept (a₁ _)) now).kept (a' _)

/-- True cells from `f + 1` holders pass the tests, if the place or all these holders stand in the set of the sheet. -/
theorem mend_passes (hD : D.Ok e₁ e₂ e₃) (z : TrueSheet D base K sh q n r low M) (h : Along D C t base k s) (m : Attends D K G sh.key s) (hu : u ∈ G)
    (sub : Q ⊆ G.erase u) (size : #Q = K.f + 1) (set : u ∈ sh.set ∨ Q ⊆ sh.set) (kept : ∀ p, Kept p none s₀ s)
    (held : ∀ j ∈ Q, Stores s₀ K (D.H (.sheet sh)) j) (filed : ∀ j ∈ Q, Filed D K [D.H (.sheet sh)] sh.key s₀ s u j) :
    Stores s K (D.H (.sheet sh)) u ∨ (val t (mend D s (K.owner u) sh (claimed D K sh s u) Q)).isSome := by
  have hH := hD.names
  obtain ⟨tr, sf, h⟩ := h
  replace h := h.trace
  replace z := z.later hH h sf
  obtain ⟨x, mu, key⟩ := m u hu
  have seat {j} (hj : j ∈ G) : (s.place (K.owner j)).seat = some (K, j) := let ⟨_, a, _⟩ := m j hj; a.seat
  have line {j} (hj : j ∈ G) := (h.seat_ok (.head _) (seat hj)).2.1
  have good {j} (hj : j ∈ G) : j ∉ K.bad D := by simp [Com.bad, line hj, (h.seat_ok (.head _) (seat hj)).1]
  have all : ∀ j ∈ Q, (K, j, D.H (.sheet sh), sh.key) ∈ (s.place (K.owner u)).claims ∧ ∃ c ∈ (s.place (K.owner u)).cells (D.H (.sheet sh)) j,
      ((∃ salt ∈ c.2, sh.meets s j u salt c.1) ∨ sh.meets s u j (saltOf D (K.owner u) sh.rid K j) c.1) ∧
        (D.at (K.owner u)).Comb sh.coin c.1 = sh.hat (D.at (K.owner u)) j u := fun j hj => by
    obtain ⟨ne, hj'⟩ := mem_erase.1 (sub hj)
    obtain ⟨y, e₀⟩ := Option.isSome_iff_exists.1 (held j hj)
    have e := (kept _).rows _ _ e₀
    obtain ⟨v, row, rfl⟩ := h.sheet_row hH (.head _) e
    obtain ⟨claim, cell⟩ := filed j hj _ v row sh e₀
    replace cell := cell (.head _)
    have true_ := z.row_true hD h (.head _) (mem_of_lookup e) (seat hj') u
    have meets {a b} (ha : a ∈ G) (hb : b ∈ G) (ne : b ≠ a) (hs : a ∈ sh.set) :
        sh.meets s a b (saltOf D (K.owner a) sh.rid K b) (M ((D.ring K).pt a) ((D.ring K).pt b)) = true := by
      obtain ⟨w, l, bound, listed⟩ := z.bound_true hH h (.head _) (mem_of_lookup e) (seat hj') (mem_sdiff.2 ⟨hs, good ha⟩)
        (mem_erase.2 ⟨ne, Com.mem_all_of_line (line hb)⟩)
      obtain rfl : K.owner a = w := (Prod.mk.inj (Option.some.inj ((line ha).symm.trans l))).1
      exact decide_eq_true ⟨_, listed, .inl ⟨rfl, bound⟩⟩
    refine ⟨claim, _, cell, ?_, ?_⟩
    · rw [true_]
      exact set.symm.imp (fun c => ⟨_, rfl, meets hj' hu ne.symm (c hj)⟩) fun c => z.good.sym _ _ ▸ meets hu hj' ne c
    · rw [true_, ring_eq h (.head _) mu.seat, ← z.ring, ← z.coin, z.good.hat sh z.listed.symm]
  have many : K.f + 1 ≤ #(claimed D K sh s u) := size ▸ card_le_card fun j hj =>
    mem_filter.2 ⟨Com.mem_all_of_line (line (mem_of_mem_erase (sub hj))), (all j hj).1⟩
  refine or_iff_not_imp_left.2 fun free => ?_
  simp only [mend, State.keepRow, mu.code, pure_bind, val_bind, val_guard, val_pure, key]
  rw [if_pos ⟨trivial, many, fun j hj => (mem_filter.1 hj).2⟩, Option.bind_some, if_pos ⟨size, fun j hj => (all j hj).2⟩, Option.bind_some,
    if_pos (Option.isNone_iff_eq_none.2 (Option.not_isSome_iff_eq_none.1 free))]
  rfl

/-- A round keeps what the places hold, and each place files the claims of all holders. A place that names the sharing stores its row, if it has `f + 1`
fitting holders. -/
theorem requests_store (hD : D.Ok e₁ e₂ e₃) (z : TrueSheet D base K sh q n r low M) (h : Along D C t base k s) (m : Attends D K G sh.key s)
    (e : Leads (On t) (requests D K G sh s) s') : Along D C t base k s' ∧ (∀ p, Kept p none s s') ∧ (∀ p, (s.place p).claims ⊆ (s'.place p).claims) ∧
      ∀ u ∈ G, (∀ j ∈ G.erase u, Stores s K (D.H (.sheet sh)) j → j ∈ claimed D K sh s' u) ∧ (K.f + 1 ≤ #(claimed D K sh s u) →
        ∀ Q ⊆ G.erase u, #Q = K.f + 1 → u ∈ sh.set ∨ Q ⊆ sh.set → (∀ j ∈ Q, Stores s K (D.H (.sheet sh)) j) → Stores s' K (D.H (.sheet sh)) u) := by
  obtain ⟨s₁, e₁, e⟩ := (leads_bind ..).1 e
  have pairs {u j} : (u, j) ∈ ((rising G).flatMap fun u => (rising (G.erase u)).map (u, ·)) ↔ u ∈ G ∧ j ∈ G.erase u := by simp [mem_rising]
  have all {j} (hj : j ∈ G) : j ∈ K.all := let ⟨_, a, _⟩ := m j hj; Com.mem_all_of_line (h.line a.seat).1
  obtain ⟨h₁, a₁, more, filed⟩ := exchanges_file (names := fun u => if K.f + 1 ≤ #(claimed D K sh s u) then [D.H (.sheet sh)] else []) hD.names m
    (fun z hz => let ⟨a, b⟩ := pairs.1 hz; ⟨a, mem_of_mem_erase b, (ne_of_mem_erase b).symm⟩) h (fun _ => .refl) e₁
  have := mendTurns_store (s₀ := s₁) (U := fun z => z.1 ∈ G ∧ K.f + 1 ≤ #(claimed D K sh s z.1) ∧ z.2.toFinset ⊆ G.erase z.1 ∧ #z.2.toFinset = K.f + 1 ∧
    (z.1 ∈ sh.set ∨ z.2.toFinset ⊆ sh.set) ∧ ∀ j ∈ z.2.toFinset, Stores s K (D.H (.sheet sh)) j) (hH := hD.names) (h := h₁) (a := fun _ => .refl)
    (b := fun _ => ⟨rfl, rfl⟩) (e := e) <| by
    rintro s₂ ⟨u, Q⟩ ⟨hu, many, sub, size, set, held⟩ h₂ a₂ same
    have a (p) := (a₁ p).trans (a₂ p)
    refine mend_passes hD z h₂ (m.kept fun _ _ => a _) hu sub size set a held fun j hj R v row sh' e => ?_
    rw [(same _).1, (same _).2]
    simpa only [if_pos many] using filed u hu j (.inr (pairs.2 ⟨hu, sub hj⟩)) R v row sh' e
  obtain ⟨h₂, a₂, same, stores⟩ := this
  refine ⟨h₂, fun p => (a₁ p).trans (a₂ p), fun p => (same p).1 ▸ more p, fun u hu => ⟨fun j hj c => ?_, fun many Q a b d f => stores (u, rising Q)
    (List.mem_flatMap.2 ⟨u, mem_rising.2 hu, List.mem_map.2 ⟨_, List.mem_sublistsLen.2 ⟨rising_sublist fun j hj => all (mem_of_mem_erase (a hj)),
      (length_rising Q).trans b⟩, rfl⟩⟩) (by simpa only [rising_toFinset] using ⟨hu, many, a, b, d, f⟩)⟩⟩
  obtain ⟨y, e'⟩ := Option.isSome_iff_exists.1 c
  obtain ⟨tr, -, h⟩ := h
  obtain ⟨v, row, rfl⟩ := h.trace.sheet_row hD.names (.head _) e'
  exact mem_filter.2 ⟨all (mem_of_mem_erase hj), (same _).1 ▸ (filed u hu j (.inr (pairs.2 ⟨hu, hj⟩)) _ v row sh e').1⟩

end KeyMoves

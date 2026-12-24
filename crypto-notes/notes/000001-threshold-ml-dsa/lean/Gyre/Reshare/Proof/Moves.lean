import Gyre.Reshare.Proof.Batch
/-! # The bijection of a whole record -/
noncomputable section
namespace Gyre.Reshare
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext header walk together
  programIn batch notesBefore spend readyIn prepareAll keyRest forget)
open Gyre.Engine (nth_lt nth_ge)
variable {p : Setup} {Γ : Suite} (G : Γ.Good) (H : Bytes → Out) (E : Rho → Mat) {N : ℕ}

/-- The name was made by a batch of the record, with its dealings. -/
def OnRecord (π : Record p) (n : Name p) : Prop := ∃ b ∈ π.batches, b.sid = n.sid ∧ b.view.head? = n.view.head?
/-- The coins of the honest dealers in the key generation. -/
def keyCoins (π : Record p) (ω : Coins p) (m : ℕ) : Rows p (Poly p) := if ∃ b ∈ π.key, ∃ i, b.Deals i m then ω.of m else 0
variable {π : Record p}
theorem Record.Formed.key_of (hπ : π.Formed (Γ := Γ) H E N) {b : Used p} (hb : b ∈ π.batches) (h : b.sid.1.name = none) :
    π.key = some b := by
  rcases List.mem_append.1 hb with hb | hb
  · simpa using hb
  · have := hπ.uses b hb; simp [h] at this
theorem Record.Formed.onRecord (hπ : π.Formed (Γ := Γ) H E N) {b : Used p} (hb : b ∈ π.batches) {n} (hn : b.sid.1.name = some n) :
    OnRecord π n := by
  obtain ⟨l, r, e⟩ := List.append_of_mem hb
  obtain ⟨b', hb', h⟩ := hπ.order l b r e n hn
  exact ⟨b', e ▸ List.mem_append_left _ hb', h⟩
theorem view_of_head {V W : View p} {D h U} (hV : V = .dealt D h :: U) (e : V.head? = W.head?) : ∃ U', W = .dealt D h :: U' := by
  subst hV
  cases W with
  | nil => simp at e
  | cons a W => exact ⟨W, by simp only [List.head?_cons, Option.some.injEq] at e; rw [← e]⟩
/-- The secret under a name on the record reads the coins of the key generation alone. -/
theorem secret_congr (hπ : π.Formed (Γ := Γ) H E N) {ω ω' : Coins p} (h : keyCoins π ω = keyCoins π ω') {n : Name p}
    (hn : OnRecord π n) (i) : (keyPoly Γ H E ω n i).eval 0 = (keyPoly Γ H E ω' n i).eval 0 := by
  induction n with
  | born c r M V rho t =>
    obtain ⟨b, hb, hs, hv⟩ := hn
    obtain ⟨D, hd, U, hV, -, -, -, -, hh, hc⟩ := hπ.head b hb
    obtain ⟨U', rfl⟩ : ∃ U', V = .dealt D hd :: U' := view_of_head hV hv
    have hk := hπ.key_of H E hb (by rw [hs]; rfl)
    have : tapePoly ω b.sid D hd = tapePoly ω' b.sid D hd := tapePoly_congr hc fun j hj hjC => by
      obtain ⟨-, m, hm, -⟩ := hh j hj hjC
      have := congrFun h m
      simp only [keyCoins, if_pos (show ∃ b ∈ π.key, ∃ i, b.Deals i m from ⟨b, hk, j, _, _, _, hV, hj, hjC, hm⟩)] at this
      exact ⟨m, hm, this⟩
    rw [hs] at this
    rw [keyPoly_born, keyPoly_born]
    simp only [sharing, Task.name, Option.elim]
    rw [show tapePoly ω (⟨.keygen c, r⟩, M) D hd = tapePoly ω' (⟨.keygen c, r⟩, M) D hd from this]
  | moved old c r M V ih =>
    obtain ⟨b, hb, hs, hv⟩ := hn
    obtain ⟨D, hd, U, hV, -⟩ := hπ.head b hb
    obtain ⟨U', rfl⟩ : ∃ U', V = .dealt D hd :: U' := view_of_head hV hv
    rw [keyPoly_moved_zero, keyPoly_moved_zero]
    exact ih (hπ.onRecord H E hb (by rw [hs]; rfl))

variable (Γ) in
/-- The amount by which a resharing's values move with the secret. -/
def amount (ω : Coins p) (old : Name p) (new : Committee p) (y : ℕ) : Fq :=
  nth (fun i => (keyPoly Γ H E ω old i).eval 0) (y % 1280) * new.offPoly.coeff (y / 1280 + 1)
/-- What the shear of a resharing gives, from `x` to `x'`. -/
def Moves (b : Used p) (x x' : Draws p G N) : Prop := ∀ D h V, b.view = .dealt D h :: V →
  (∀ i m, b.Deals i m → ∀ k ∈ h i,
    header (rowsOf b.sid) (dealt x'.1 b.sid.1.com m) k.gamma = header (rowsOf b.sid) (dealt x.1 b.sid.1.com m) k.gamma) ∧
  (∀ i m, b.Deals i m → ∀ t, ∀ c ∈ b.sid.1.com.padded,
    b.sid.1.com.at (dealt x'.1 b.sid.1.com m t) c = b.sid.1.com.at (dealt x.1 b.sid.1.com m t) c) ∧
  ∀ old new, b.sid.1.kind = .reshare old new → ∀ y < size b.sid D,
    tapeClear x'.1 b.sid D h y = tapeClear x.1 b.sid D h y + amount Γ H E x.1 old new y
def deals (b : Used p) : ℕ ⊕ Unit ⊕ Fin N → Prop | .inl m => ∃ i, b.Deals i m | _ => False
theorem amount_congr (hπ : π.Formed (Γ := Γ) H E N) {b : Used p} (hb : b ∈ π.batches) {old new}
    (hk : b.sid.1.kind = .reshare old new) {ω ω' : Coins p} (h : keyCoins π ω = keyCoins π ω') :
    amount Γ H E ω old new = amount Γ H E ω' old new := by
  funext y
  have : (fun i => (keyPoly Γ H E ω old i).eval 0) = fun i => (keyPoly Γ H E ω' old i).eval 0 :=
    funext (secret_congr H E hπ h (hπ.onRecord H E hb (by simp only [Task.name, hk])))
  simp only [amount, this]
theorem keyCoins_of {ω ω' : Coins p}
    (h : ∀ m, (∃ b ∈ π.key, ∃ i, b.Deals i m) → ω.of m = ω'.of m) : keyCoins π ω = keyCoins π ω' := by
  funext m; unfold keyCoins; split
  · exact h m ‹_›
  · rfl
theorem Record.Formed.not_key (hπ : π.Formed (Γ := Γ) H E N) {b : Used p} (hb : b ∈ π.batches) (hn : b.sid.1.name.isSome) {m}
    (h : ∃ b ∈ π.key, ∃ i, b.Deals i m) : ¬ ∃ i, b.Deals i m := by
  rintro ⟨i, hi⟩
  obtain ⟨b', hb', i', hi'⟩ := h
  obtain ⟨b₀, c, h0, hc⟩ := hπ.key
  obtain rfl : b' = b₀ := by simpa [h0] using hb'.symm
  obtain ⟨rfl, -⟩ := hπ.apart b hb b' (List.mem_append_left _ (by simp [h0])) i i' m hi hi'
  simp [Task.name, hc] at hn
theorem one_move (hπ : π.Formed (Γ := Γ) H E N) {b : Used p} (hb : b ∈ π.batches) {old new}
    (hk : b.sid.1.kind = .reshare old new) : ∃ Λ : Draws p G N ≃ Draws p G N, ∀ x,
      (∀ c, ¬ deals b c → coord G c (Λ x) = coord G c x) ∧ Moves G H E b x (Λ x) ∧ keyCoins π (Λ x).1 = keyCoins π x.1 := by
  obtain ⟨D, h, V, hV, -⟩ := hπ.head b hb
  obtain ⟨sh, hsh⟩ := batch_section H E hπ hb hV
  let a (ω : Coins p) : Fin (size b.sid D) → Fq := fun y => amount Γ H E ω old new y
  have hkey (ω : Coins p) (e) : keyCoins π (ω + sh e) = keyCoins π ω := keyCoins_of fun m hm =>
    (hsh e ω).2.1 m (hπ.not_key H E hb (by simp [Task.name, hk]) hm)
  have ha (ω : Coins p) (e) : a (ω + sh e) = a ω := by simp only [a, amount_congr H E hπ hb hk (hkey ω e)]
  refine ⟨⟨fun x => (x.1 + sh (a x.1), x.2), fun x => (x.1 + sh (-a x.1), x.2), fun x => ?_, fun x => ?_⟩, fun x => ?_⟩
  · simp only [ha]; rw [add_assoc, ← map_add]; simp
  · simp only [ha]; rw [add_assoc, ← map_add]; simp
  obtain ⟨h1, h2, h3, h4⟩ := hsh (a x.1) x.1
  refine ⟨?_, fun D' h' V' hV' => ?_, hkey _ _⟩
  · rintro (m | _ | j) hc
    · exact congrArg Sum.inl (h2 m hc)
    · rfl
    · rfl
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (D' = D ∧ h' = h) ∧ V' = V := by simpa [hV] using hV'.symm
  refine ⟨h3, fun i m _ => h4 m, fun old' new' e y hy => ?_⟩
  obtain ⟨rfl, rfl⟩ : old = old' ∧ new = new' := by simpa [hk] using e
  exact congrFun h1 ⟨y, hy⟩

def Used.IsMove (b : Used p) : Prop := ∃ old new, b.sid.1.kind = .reshare old new
theorem dealt_congr {ω ω' : Coins p} {m : ℕ} (h : ω.of m = ω'.of m) (c : Committee p) : dealt ω c m = dealt ω' c m := by
  funext t; simp only [dealt, h]
theorem tape_of_deals (hπ : π.Formed (Γ := Γ) H E N) {b : Used p} (hb : b ∈ π.batches) {D h V} (hV : b.view = .dealt D h :: V)
    {ω ω' : Coins p} (e : ∀ i m, b.Deals i m → ω.of m = ω'.of m) : tapeClear ω b.sid D h = tapeClear ω' b.sid D h := by
  obtain ⟨D', h', V', hV', -, -, -, -, hh, hc⟩ := hπ.head b hb
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (D' = D ∧ h' = h) ∧ V' = V := by simpa [hV] using hV'.symm
  exact tapeClear_congr hc fun i hi hiC => by
    obtain ⟨-, m, hm, -⟩ := hh i hi hiC
    exact ⟨m, hm, e i m ⟨_, _, _, hV, hi, hiC, hm⟩⟩
/-- All resharings of the record at once. -/
theorem all_moves (hπ : π.Formed (Γ := Γ) H E N) : ∃ U : Draws p G N ≃ Draws p G N, ∀ x,
    (∀ c, (∀ b ∈ π.batches, b.IsMove → ¬ deals b c) → coord G c (U x) = coord G c x) ∧
    (∀ b ∈ π.batches, b.IsMove → Moves G H E b x (U x)) ∧ keyCoins π (U x).1 = keyCoins π x.1 := by
  obtain ⟨U, hU⟩ := exists_compose_over (T := fun _ => Rows p (Poly p) ⊕ KeyDraw ⊕ G.Draw) (coord G) (fun x => keyCoins π x.1)
    (deals (N := N)) (Moves G H E) (π.batches.filter (·.IsMove)) ((List.Nodup.of_map _ hπ.nodup).filter _)
    (by
      rintro b hb b' hb' (m | _ | j) h h'
      · obtain ⟨i, h⟩ := h; obtain ⟨i', h'⟩ := h'
        exact (hπ.apart b (List.mem_filter.1 hb).1 b' (List.mem_filter.1 hb').1 i i' m h h').1
      · exact h.elim
      · exact h.elim)
    (fun b hb x x' y y' e₀ e e' hf D h V hV => by
      have hb := (List.mem_filter.1 hb).1
      have c {x y : Draws p G N} (e : ∀ c, deals b c → coord G c x = coord G c y) (i m) (hd : b.Deals i m) :
        x.1.of m = y.1.of m := Sum.inl.inj (e (.inl m) ⟨i, hd⟩)
      obtain ⟨f1, f2, f3⟩ := hf D h V hV
      refine ⟨fun i m hd k hk => ?_, fun i m hd t a ha => ?_, fun old new hk z hz => ?_⟩
      · rw [← dealt_congr (c e i m hd), ← dealt_congr (c e' i m hd)]; exact f1 i m hd k hk
      · rw [← dealt_congr (c e i m hd), ← dealt_congr (c e' i m hd)]; exact f2 i m hd t a ha
      · rw [← tape_of_deals H E hπ hb hV (c e), ← tape_of_deals H E hπ hb hV (c e'), ← amount_congr H E hπ hb hk e₀]
        exact f3 old new hk z hz)
    (fun b hb => by
      obtain ⟨hb, hm⟩ := List.mem_filter.1 hb
      obtain ⟨old, new, hk⟩ : b.IsMove := by simpa using hm
      exact one_move G H E hπ hb hk)
  refine ⟨U, fun x => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hU x
  exact ⟨fun c hc => h1 c fun b hb => hc b (List.mem_filter.1 hb).1 (by simpa using (List.mem_filter.1 hb).2),
    fun b hb hm => h2 b (List.mem_filter.2 ⟨hb, by simpa using hm⟩), h3⟩

theorem Fact.congr (hπ : π.Formed (Γ := Γ) H E N) {b : Used p} (hb : b ∈ π.batches) {x x' y y' : Draws p G N}
    (e : ∀ c, touches π b c → coord G c x = coord G c y) (e' : ∀ c, touches π b c → coord G c x' = coord G c y')
    (hf : Fact G H E π b x x') : Fact G H E π b y y' := by
  intro D h V hV
  have c {x y : Draws p G N} (e : ∀ c, touches π b c → coord G c x = coord G c y) (i m) (hd : b.Deals i m) :
    x.1.of m = y.1.of m := Sum.inl.inj (e (.inl m) ⟨i, hd⟩)
  have ht {x y : Draws p G N} (e : ∀ c, touches π b c → coord G c x = coord G c y) :
    tapeClear x.1 b.sid D h = tapeClear y.1 b.sid D h := tape_of_deals H E hπ hb hV (c e)
  obtain ⟨f1, f1', f2⟩ := hf D h V hV
  refine ⟨fun i m hd k hk => ?_, fun i m hd t a ha => ?_, fun s1 h1 => ?_⟩
  · rw [← dealt_congr (c e i m hd), ← dealt_congr (c e' i m hd)]; exact f1 i m hd k hk
  · rw [← dealt_congr (c e i m hd), ← dealt_congr (c e' i m hd)]; exact f1' i m hd t a ha
  have hm : materialOf y'.1 b = materialOf x'.1 b := by simp only [materialOf, hV, ht e']
  have hr : readyOf (Γ := Γ) E y'.1 b = readyOf E x'.1 b := by
    unfold readyOf; rw [hV]; cases b.sid.1.kind <;> simp only [ht e']
  obtain ⟨f3, f4, f5⟩ := f2 s1 (by rw [clear, ht e']; exact h1)
  refine ⟨fun s2 => by rw [clear, ← ht e]; exact f3 s2, fun hk m hm' => ?_, fun name w B hk j a hj r hr' => ?_⟩
  · rw [← Sum.inl.inj (Sum.inr.inj (e (.inr (.inl ())) hk))]; exact f4 hk m (hm ▸ hm')
  · rw [← Sum.inr.inj (Sum.inr.inj (e (.inr (.inr j)) ⟨a, hj⟩))]; exact f5 name w B hk j a hj r (hr ▸ hr')
theorem touches_apart (hπ : π.Formed (Γ := Γ) H E N) {b b' : Used p} (hb : b ∈ π.batches) (hb' : b' ∈ π.batches)
    (c : ℕ ⊕ Unit ⊕ Fin N) (h : touches π b c) (h' : touches π b' c) : b = b' := by
  rcases c with m | _ | j
  · obtain ⟨i, h⟩ := h; obtain ⟨i', h'⟩ := h'
    exact (hπ.apart b hb b' hb' i i' m h h').1
  · exact Option.some.inj ((hπ.key_of H E hb h).symm.trans (hπ.key_of H E hb' h'))
  · obtain ⟨a, h⟩ := h; obtain ⟨a', h'⟩ := h'
    exact List.inj_on_of_nodup_map hπ.nodup hb hb' (congrArg Prod.fst (Option.some.inj (h.symm.trans h')))
/-- The key generation and all signing batches at once. -/
theorem all_others (hπ : π.Formed (Γ := Γ) H E N) : ∃ Θ : Draws p G N ≃ Draws p G N, ∀ x,
    (∀ c, (∀ b ∈ π.batches, ¬ b.IsMove → ¬ touches π b c) → coord G c (Θ x) = coord G c x) ∧
    ∀ b ∈ π.batches, ¬ b.IsMove → Fact G H E π b x (Θ x) := by
  obtain ⟨Θ, hΘ⟩ := Engine.exists_compose (T := fun _ => Rows p (Poly p) ⊕ KeyDraw ⊕ G.Draw) (coord G) (touches π) (Fact G H E π)
    (fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial) (π.batches.filter (¬ ·.IsMove))
    ((List.Nodup.of_map _ hπ.nodup).filter _)
    (fun b hb b' hb' => touches_apart H E hπ (List.mem_filter.1 hb).1 (List.mem_filter.1 hb').1)
    (fun b hb x x' y y' e e' => Fact.congr G H E hπ (List.mem_filter.1 hb).1 e e')
    (fun b hb => by
      obtain ⟨hb, hm⟩ := List.mem_filter.1 hb
      cases hk : b.sid.1.kind with
      | keygen c => exact one_key G H E hπ hb hk
      | sign name w B => exact one_sign G H E hπ hb hk
      | reshare old new => exact absurd (show b.IsMove from ⟨old, new, hk⟩) (by simpa using hm))
  refine ⟨Θ, fun x => ?_⟩
  obtain ⟨h1, h2, -⟩ := hΘ x
  exact ⟨fun c hc => h1 c fun b hb => hc b (List.mem_filter.1 hb).1 (by simpa using (List.mem_filter.1 hb).2),
    fun b hb hm => h2 b (List.mem_filter.2 ⟨hb, by simpa using hm⟩)⟩
end Gyre.Reshare

import Moulin.Proof.Engine.TossLaw
open Common Common.Coin Common.Hop
noncomputable section
namespace Moulin.Engine.Toss
open Classical Finset Function
open _root_.Common (ofCoins Two)
open Common.Hop (Weigh lower)
open _root_.Common (onBelow Nothing)
variable {G : Setup} {F : Face G} {α β σ Q Q' Z : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

theorem calls_mono {c : Q → Bool} {p : Common.Prog Q R β} {n m : ℕ} (h : Law.Calls c p n) (l : n ≤ m) :
    Law.Calls c p m := by
  induction p generalizing n m with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (h b hb) l
  | ask x k ih => exact ⟨h.1.trans l, fun r => ih r (h.2 r) (by omega)⟩
theorem calls_bind {c : Q → Bool} {p : Common.Prog Q R β} {f : β → Common.Prog Q R α} {n m : ℕ} (h : Law.Calls c p n)
    (hf : ∀ b, Law.Calls c (f b) m) : Law.Calls c (p >>= f) (n + m) := by
  induction p generalizing n with
  | ret a => exact calls_mono (hf a) (Nat.le_add_left _ _)
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1.trans (Nat.le_add_right _ _), fun r => calls_mono (ih r (h.2 r)) (by have := h.1; omega)⟩
theorem calls_map {c : Q → Bool} {p : Common.Prog Q R β} (f : β → α) {n : ℕ} (h : Law.Calls c p n) :
    Law.Calls c (f <$> p) n := calls_bind (m := 0) h fun _ => trivial
theorem calls_serve {c : Q → Bool} {c' : Q' → Bool} {h : (x : Q) → σ → Common.Prog Q' R' (R x × σ)}
    (hh : ∀ x s, Law.Calls c' (h x s) (c x).toNat) {q : Coin.Prog Q R β} {n : ℕ} (hq : q.Calls c n) (s : σ) :
    Law.Calls c' ((ofCoins q).serve h s) n := by
  induction q generalizing n s with
  | ret a => trivial
  | coin m k ih => exact fun i _ => ih i (hq i) s
  | ask x k ih => exact calls_mono (calls_bind (hh x s) fun r => ih r.1 (hq.2 r.1) r.2) (by have := hq.1; omega)
theorem calls_side (c : Q → Bool) (p : Common.Prog Z V β) :
    Law.Calls (onBelow c) (p.via (R' := Two R V) fun z => Common.call (Sum.inr z)) 0 := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b
  | ask z k ih => exact ⟨le_rfl, ih⟩
theorem spends_true {c : Q → Bool} {p : Common.Prog Q R β} {n : ℕ} (h : Law.Calls c p n) :
    Law.Spends c p n fun _ _ => True := Law.calls_iff.1 h

variable {c : Down F → Bool} {κ : Reader G}
theorem opens_calls (h : ∀ e d f, c (.pick e d f) = c (.move .look)) (n : ℕ) (u : Opened G) :
    (opens κ n u).Calls c (2 * (c (.move .look)).toNat) := by
  refine ⟨by omega, fun seen => ?_⟩
  change Coin.Prog.Calls c (match seen[n]? with | some (j, d, some e) => _ | _ => _) _
  split
  · dsimp only
    split_ifs
    · trivial
    · exact fun _ => trivial
    · exact ⟨by rw [h]; omega, fun _ => trivial⟩
  · trivial
theorem calls_bind' {q : Coin.Prog Q R β} {f : β → Coin.Prog Q R α} {c : Q → Bool} {n m : ℕ} (h : q.Calls c n) (hf : ∀ b, (f b).Calls c m) :
    (q >>= f).Calls c (n + m) := by
  have mono {γ : Type} (p : Coin.Prog Q R γ) : ∀ n m, p.Calls c n → n ≤ m → p.Calls c m := by
    induction p with
    | ret a => exact fun _ _ _ _ => trivial
    | coin q k ih => exact fun n m h l b => ih b n m (h b) l
    | ask x k ih => exact fun n m h l => ⟨h.1.trans l, fun r => ih r _ _ (h.2 r) (by omega)⟩
  induction q generalizing n with
  | ret a => exact mono _ _ _ (hf a) (Nat.le_add_left _ _)
  | coin q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1.trans (Nat.le_add_right _ _), fun r => mono _ _ _ (ih r (h.2 r)) (by have := h.1; omega)⟩
theorem layer_calls {o : F.Q → Bool} {a b : Bool} (ha : ∀ p, c (.ask p) = a) (hb : ∀ y : Move F, y.isOra o = false → c (.move y) = b)
    (hp : ∀ e d f, c (.pick e d f) = b) (hf : ∀ e d v, c (.fix e d v) = false) {x : Act F} (hx : ¬ x.isOra o) (u : Opened G) :
    (layer κ x u).Calls c (a.toNat + 4 * b.toNat) := by
  have hl : c (.move .look) = b := hb _ rfl
  have other (y : Move F) (hy : y.isOra o = false) {γ : Type} (g : y.Reply → γ) {n} (l : b.toNat ≤ n) :
      Coin.Prog.Calls c (g <$> (Coin.call (Down.move y) : Coin.Prog _ Down.Reply y.Reply)) n := ⟨by rw [hb y hy]; exact l, fun _ => trivial⟩
  rcases x with x | p
  · cases x with
    | reply n r held off =>
      have go : Coin.Prog.Calls c (Coin.call (Down.move (.reply n r held off)) >>= fun y : Seen G =>
          (fun z => (((y, z.1), z.2) : (Seen G × Option Piece) × Opened G)) <$> opens κ n u) (b.toNat + (2 * b.toNat + 0)) :=
        calls_bind' ⟨by rw [hb _ rfl], fun _ => trivial⟩ fun _ =>
          calls_bind' (hl ▸ opens_calls (fun e d f => (hp e d f).trans hl.symm) n u) fun _ => trivial
      refine ⟨by rw [hl]; omega, fun seen => ?_⟩
      rw [hl, show a.toNat + 4 * b.toNat - b.toNat = a.toNat + (0 + (b.toNat + (2 * b.toNat + 0))) by omega]
      change Coin.Prog.Calls c (match seen[n]? with | some (j, d, some e) => _ | _ => _) _
      split
      · dsimp only
        split_ifs
        · exact calls_bind' ⟨by rw [ha], fun _ => trivial⟩ fun _ => calls_bind' ⟨by rw [hf]; rfl, fun _ => trivial⟩ fun _ => go
        · exact calls_bind' (q := pure ()) (f := fun _ => _) (n := a.toNat) trivial fun _ => (Nat.zero_add _).symm ▸ go
        · exact other (.audit n) rfl _ (by omega)
      · exact calls_bind' (q := pure ()) (f := fun _ => _) (n := a.toNat) trivial fun _ => (Nat.zero_add _).symm ▸ go
    | coin e d => trivial
    | base y => exact other (.base y) (Bool.eq_false_iff.2 hx) _ (by omega)
    | start j t => exact other (.start j t) rfl _ (by omega)
    | audit n => exact other (.audit n) rfl _ (by omega)
    | pass n v => exact other (.pass n v) rfl _ (by omega)
    | look => exact other .look rfl _ (by omega)
  · exact absurd rfl hx
def asks (o : F.Q → Bool) : Down F → Bool | .move y => y.isOra o | .ask _ => true | _ => false
def sends (o : F.Q → Bool) : Down F → Bool | .move y => !y.isOra o | .pick .. => true | _ => false
theorem layer_asks {o : F.Q → Bool} {x : Act F} (hx : ¬ x.isOra o) (u : Opened G) : (layer κ x u).Calls (asks o) 1 :=
  layer_calls (a := true) (b := false) (fun _ => rfl) (fun _ h => by simpa [asks] using h) (fun _ _ _ => rfl) (fun _ _ _ => rfl) hx u
theorem layer_sends {o : F.Q → Bool} {x : Act F} (hx : ¬ x.isOra o) (u : Opened G) : (layer κ x u).Calls (sends o) 4 :=
  layer_calls (a := false) (b := true) (fun _ => rfl) (fun _ h => by simpa [sends] using h) (fun _ _ _ => rfl) (fun _ _ _ => rfl) hx u

def reads (T : Point G → Option (Val G)) : (x : Act F) → Common.Prog (Move F ⊕ Point G) (Two Move.Reply fun _ => Val G) x.Reply
  | .oracle p => (T p).elim (Common.call (Sum.inr p)) pure
  | .move y => (·, none) <$> Common.call (Sum.inl y)
theorem passing : Passing := fun G F α κ o => by
  refine ⟨⟨reads, fun t x hx => ?_, fun T x k hx => ?_⟩, ⟨fun _ => trivial, fun x t hx _ => spends_true ?_, fun _ _ _ => trivial⟩,
    ⟨fun _ => trivial, fun x t hx _ => spends_true ?_, fun _ _ _ => trivial⟩⟩
  · rcases x with (y | _ | _ | _ | _ | _ | _) | p
    · rfl
    iterate 6 cases hx
    show (_ <$> Common.Prog.bind (idle (.ask p) t.2) _) = _
    simp only [idle, reads]
    cases t.2 p <;> rfl
  · rcases x with (y | _ | _ | _ | _ | _ | _) | p
    · exact ⟨hx, le_max_left _ _, fun _ => trivial⟩
    iterate 6 cases hx
    simp only [reads]
    cases T p
    exacts [⟨le_max_right _ _, fun _ => trivial⟩, trivial]
  · refine calls_map _ (calls_serve (h := idle) (fun y S => ?_) (layer_asks hx t.1) t.2)
    cases y with
    | move y => exact ⟨le_rfl, fun _ => trivial⟩
    | ask p => simp only [idle]; cases S p; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
    | fix e d v => trivial
    | pick e d f => exact fun _ _ => ⟨le_rfl, fun _ _ _ => trivial⟩
  · refine calls_map _ (calls_serve (h := idle) (fun y S => ?_) (layer_sends hx t.1) t.2)
    cases y with
    | move y => exact ⟨le_rfl, fun _ => trivial⟩
    | ask p => simp only [idle]; cases S p; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
    | fix e d v => trivial
    | pick e d f => exact fun _ _ => ⟨le_rfl, fun _ _ _ => trivial⟩

variable (K : After F α) (ρ : Rules G)
attribute [local irreducible] crs
abbrev Below (G : Setup) := Redraw.Call.Reply (X := Point G) (S := Piece) (Val G)
def boxAsk (p : Point G) : Common.Prog (_ ⊕ K.Z) (Two (Below G) K.V) (Val G) := Common.call (R := Two (Below G) K.V) (Sum.inl (Redraw.Call.ask p))
def boxPick (f : Piece → Point G) : Common.Prog (_ ⊕ K.Z) (Two (Below G) K.V) Piece :=
  Common.call (R := Two (Below G) K.V) (Sum.inl (Redraw.Call.set (picks f))) >>= fun z : Option (List (Point G) × Piece) =>
    z.elim (sample (Common.unif Piece)) fun z => pure z.2
abbrev isAsk : Redraw.Call (Point G) Piece → Bool := (· matches .ask _)
theorem over_steps (o : F.Q → Bool) :
    (K.over κ ρ (boxAsk K) (boxPick K)).Steps (Act.isOra o) (onBelow isAsk) (fun _ => True) 1 := by
  refine ⟨fun _ => spends_true (calls_mono (calls_side _ _) (Nat.zero_le _)), fun x t hx _ => spends_true ?_,
    fun _ _ _ => calls_mono (calls_side _ _) (Nat.zero_le _)⟩
  refine calls_map _ (calls_serve (h := inner K ρ t.1 (boxAsk K) (boxPick K)) (fun y w => ?_) (layer_asks hx t.2.1) t.2.2)
  cases y with
  | move y => exact calls_map _ (calls_mono (calls_side _ _) (Nat.zero_le _))
  | ask p => exact ⟨le_rfl, fun _ => trivial⟩
  | fix e d v => trivial
  | pick e d f => exact ⟨le_rfl, fun z => by cases z; exacts [fun _ _ => trivial, trivial]⟩
theorem weigh_side {o' : Q → Bool} {k n : ℕ} {p : Common.Prog (Empty ⊕ Z) (Two Nothing V) β} (h : Weigh (fun _ => false) k p n) :
    Weigh o' k ((raise p).via (R' := Two R V) fun z => Common.call (Sum.inr z)) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q f ih => exact h
  | ask x f ih =>
    rcases x with e | z
    · exact e.elim
    · exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem weigh_map {o' : Q → Bool} {k n m : ℕ} {p : Common.Prog (Q ⊕ Z) (Two R V) β} (f : β → α) (h : Weigh o' k p n) (l : n ≤ m) :
    Weigh o' k (f <$> p) m := by
  induction p generalizing n m with
  | ret a => trivial
  | draw q g ih => exact h
  | ask x g ih =>
    rcases x with x | z
    · exact ⟨h.1, h.2.1.trans l, fun r => ih r (h.2.2 r) (by omega)⟩
    · exact ⟨h.1.trans l, fun r => ih r (h.2 r) (by omega)⟩
theorem over_profile {o : F.Q → Bool} (hK : K.ideal.Profile o (fun _ => false) fun _ => 1) :
    (K.over κ ρ (boxAsk K) (boxPick K)).Profile (Act.isOra o) isAsk (max · 1) := fun x (t : Crs G × Opened G × World G × K.σ) hx => by
  rcases x with (y | _ | _ | _ | _ | _ | _) | p
  rotate_left
  iterate 6 cases hx
  · exact ⟨boxAsk K p, rfl, fun k => ⟨rfl, le_max_left _ _, fun _ => trivial⟩⟩
  obtain ⟨g, e, hw⟩ : ∃ g : Common.Prog K.Z K.V (F.R y), K.answer y t.2.2.2 = (·, t.2.2.2) <$> g ∧
      ∀ k, Weigh isAsk k (K.beside g : Common.Prog _ (Two (Below G) K.V) _) 1 :=
    let ⟨f, hf, hw⟩ := hK y t.2.2.2 hx
    ⟨raise f, (raise_lower _).symm.trans ((congrArg raise hf).trans (raise_map _ _)),
      fun k => weigh_side (hw k)⟩
  by_cases ho : F.outer y
  · refine ⟨(fun r => (some r, none)) <$> K.beside g, ?_, fun k => weigh_map _ (hw k) (le_max_right _ _)⟩
    show _ <$> Common.Prog.bind (inner K ρ t.1 (boxAsk K) (boxPick K) (.move (.base y)) t.2.2) _ = _
    rw [inner, answer, if_pos ho]
    show _ <$> Common.Prog.bind (_ <$> K.beside (Common.Prog.bind (K.answer y t.2.2.2) _)) _ = _
    rw [e]
    clear e hw
    induction g with
    | ret a => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
    | ask z k ih => exact congrArg (Common.Prog.ask _) (funext ih)
  · refine ⟨pure (none, none), ?_, fun _ => trivial⟩
    show _ <$> Common.Prog.bind (inner K ρ t.1 (boxAsk K) (boxPick K) (.move (.base y)) t.2.2) _ = _
    rw [inner, answer, if_neg ho]; rfl
end Moulin.Engine.Toss

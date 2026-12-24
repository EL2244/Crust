import Common.Channels.Proof.SoundCode
/-! # The facts on tags, commitments and offers that make a passed check true -/
noncomputable section
namespace Common.Channels
open Classical Finset Function Common.Threshold Suite
variable {τ : Types} [LinearOrder τ.Id] {ρ : Rounds τ.Id} {Γ : Suite ρ} (bad : τ.Id → Prop)

/-- The sender with the state `l` has echoed this entry at the view `v`. -/
def Made (l : Γ.Local) (v : Γ.View) : Label Γ.Fp Γ.W Γ.Rnd → Prop
  | .commitment c => ∃ r, l.own v.1 = some (v.2, c, r)
  | .opening r => ∃ h c L, l.own v.1 = some (h, c, r) ∧ l.got v.1 = some L ∧ v.2 = h ++ [.inl (listOf v.1.2 L)]
  | _ => True
/-- The list `L` holds each honest party's commitment at one history, and `σ` is the part that it fixes. -/
def Agrees (loc : τ.Id → Γ.Local) (G : GTable Γ) (side : ρ.At → τ.Id → ρ.D) (S : Finset Γ.Fp) (a : ρ.At)
    (L : τ.Id → Γ.Com) (σ : ρ.D) : Prop :=
  (∃ h, ∀ j ∈ honest bad a.2, ∃ r, (loc j).own a = some (h, L j, r)) ∧ (∀ j ∈ a.2, (L j).1 ∈ S) ∧
    σ = ∑ j ∈ a.2.filter bad, extract G a j (L j) + ∑ j ∈ honest bad a.2, side a j
structure Sure (loc : τ.Id → Γ.Local) (cur : τ.Id → Option Γ.Proof) (b : Board ρ) (G : GTable Γ) (T : Table Γ)
    (opened : Γ.View → τ.Id → Option ρ.D) (side : ρ.At → τ.Id → ρ.D) (S : Finset Γ.Fp) : Prop where
  good : ∀ j a, ((loc j).own a).isSome → ¬ bad j
  tags : ∀ k, (T k).isSome → Made (loc k.2.2.1) k.2.2.2.2 k.2.1 ∨ (loc k.2.2.2.1).dead k.2.2.2.2.1
  prog : ∀ j a h c r, (loc j).own a = some (h, c, r) → ((loc j).got a).isSome →
    ∃ m, opened (a, h) j = some m ∧ G (ρ.ctx a.1, j, r) = some (c.1, c.2 - Γ.enc (m + side a j))
  sum : ∀ v : Γ.View, (∀ j ∈ honest bad v.1.2, (opened v j).isSome) →
    ∑ j ∈ honest bad v.1.2, (opened v j).getD 0 = ∑ j ∈ honest bad v.1.2, (b.vowed v.1 j).getD 0
  got : ∀ k a L, (loc k).got a = some L → ∃ σ, b.counted a k = some σ ∧ Agrees bad loc G side S a L σ
  offered : ∀ k a L tags, cur k = some (.commitments a L tags) → ∃ σ, b.offer k = some (a, σ) ∧ Agrees bad loc G side S a L σ
  apart : Apart bad S G
/-- What a party has fixed stays fixed. -/
def Later (l l' : Γ.Local) : Prop := ∀ a, (∀ h c r, l.own a = some (h, c, r) → ∃ r', l'.own a = some (h, c, r') ∧
  ((l.got a).isSome → r' = r)) ∧ (∀ L, l.got a = some L → l'.got a = some L) ∧ (l.dead a → l'.dead a)
variable {bad} {loc loc' : τ.Id → Γ.Local} {cur cur' : τ.Id → Option Γ.Proof} {b b' : Board ρ} {G G' : GTable Γ} {T T' : Table Γ}
  {opened : Γ.View → τ.Id → Option ρ.D} {side side' : ρ.At → τ.Id → ρ.D} {S S' : Finset Γ.Fp} {i : τ.Id}
theorem Later.refl (l : Γ.Local) : Later l l := fun _ => ⟨fun _ _ r e => ⟨r, e, fun _ => rfl⟩, fun _ => id, id⟩
theorem later_update {l : Γ.Local} (h : Later (loc i) l) (j) : Later (loc j) (update loc i l j) := by
  by_cases e : j = i
  · rw [e, update_self]; exact h
  · rw [update_of_ne e]; exact .refl _
theorem Made.later {l l' : Γ.Local} {v x} (h : Made l v x) (k : Later l l') : Made l' v x := by
  cases x with
  | commitment c => obtain ⟨r, e⟩ := h; obtain ⟨r', e', -⟩ := (k _).1 _ _ _ e; exact ⟨r', e'⟩
  | opening r =>
    obtain ⟨h, c, L, e, g, e'⟩ := h
    obtain ⟨r', o, rr⟩ := (k _).1 _ _ _ e
    exact ⟨h, c, L, rr (by rw [g]; rfl) ▸ o, (k _).2.1 _ g, e'⟩
  | _ => trivial
theorem Agrees.later {a L σ} (h : Agrees bad loc G side S a L σ) (k : ∀ j, Later (loc j) (loc' j)) (hS : S ⊆ S')
    (hs : ∀ j, ((loc j).own a).isSome → side' a j = side a j)
    (hG : ∀ j c, bad j → c.1 ∈ S → extract G' a j c = extract G a j c) : Agrees bad loc' G' side' S' a L σ := by
  obtain ⟨⟨h₀, h1⟩, h2, h3⟩ := h
  refine ⟨⟨h₀, fun j hj => ?_⟩, fun j hj => hS (h2 j hj), h3.trans (congrArg₂ _ (sum_congr rfl fun j hj => ?_) (sum_congr rfl fun j hj => ?_))⟩
  · obtain ⟨r, e⟩ := h1 j hj; obtain ⟨r', e', -⟩ := (k j a).1 _ _ _ e; exact ⟨r', e'⟩
  · exact (hG j _ (mem_filter.1 hj).2 (h2 j (mem_filter.1 hj).1)).symm
  · obtain ⟨r, e⟩ := h1 j hj; exact (hs j (by rw [e]; rfl)).symm
theorem tags_later (h : Sure bad loc cur b G T opened side S) (k : ∀ j, Later (loc j) (loc' j))
    (hT : ∀ x, (T' x).isSome → (T x).isSome ∨ Made (loc' x.2.2.1) x.2.2.2.2 x.2.1 ∨ (loc' x.2.2.2.1).dead x.2.2.2.2.1) (x)
    (hx : (T' x).isSome) : Made (loc' x.2.2.1) x.2.2.2.2 x.2.1 ∨ (loc' x.2.2.2.1).dead x.2.2.2.2.1 :=
  (hT x hx).elim (fun o => (h.tags x o).imp (·.later (k _)) (k _ _).2.2) id
theorem Sure.init : Sure (Γ := Γ) bad (fun _ => .init Γ) (fun _ => none) (.init ρ) (fun _ => none) (fun _ => none) (fun _ _ => none)
    (fun _ _ => 0) ∅ := by
  constructor <;> simp [Local.init, Board.init, Apart]
/-- Changes that leave commitments, accepted lists and the counted shares as they are. -/
theorem Sure.same (h : Sure bad loc cur b G T opened side S) {l : Γ.Local} {k : ℕ}
    (hl : l.own = (loc i).own ∧ l.got = (loc i).got ∧ ∀ a, (loc i).dead a → l.dead a)
    (hb : b'.vowed = b.vowed ∧ b'.counted = b.counted) (hG : Grown bad S G S' G' k) {S''} (hS : S' ⊆ S'')
    (hT : ∀ x, (T' x).isSome → (T x).isSome ∨ Made (update loc i l x.2.2.1) x.2.2.2.2 x.2.1 ∨
      (update loc i l x.2.2.2.1).dead x.2.2.2.2.1)
    (ho : ∀ j a L tags, cur' j = some (.commitments a L tags) → (cur j = cur' j ∧ b'.offer j = b.offer j) ∨
      ∃ σ, b'.offer j = some (a, σ) ∧ Agrees bad (update loc i l) G' side S'' a L σ) :
    Sure bad (update loc i l) cur' b' G' T' opened side S'' := by
  have e (j) : (update loc i l j).own = (loc j).own ∧ (update loc i l j).got = (loc j).got := by
    by_cases c : j = i
    · subst c; rw [update_self]; exact ⟨hl.1, hl.2.1⟩
    · rw [update_of_ne c]; exact ⟨rfl, rfl⟩
  have k := later_update (loc := loc) (i := i) (l := l) fun a =>
    ⟨fun _ _ r e => ⟨r, hl.1 ▸ e, fun _ => rfl⟩, fun _ e => hl.2.1 ▸ e, hl.2.2 a⟩
  have ag {a L σ} (x : Agrees bad loc G side S a L σ) : Agrees bad (update loc i l) G' side S'' a L σ :=
    x.later k (hG.sub.trans hS) (fun _ _ => rfl) fun j c _ m => hG.extract a j m
  refine ⟨fun j a => (e j).1 ▸ h.good j a, tags_later h k hT, fun j a h' c r o g => ?_, hb.1 ▸ h.sum, fun j a L g => ?_,
    fun j a L tags c => ?_, fun c j r y m e => ⟨hS (hG.apart c j r y m e).1, (hG.apart c j r y m e).2⟩⟩
  · obtain ⟨m, h1, h2⟩ := h.prog j a h' c r ((e j).1 ▸ o) ((e j).2 ▸ g)
    exact ⟨m, h1, hG.keep _ _ h2⟩
  · obtain ⟨σ, h1, h2⟩ := h.got j a L ((e j).2 ▸ g)
    exact ⟨σ, hb.2 ▸ h1, ag h2⟩
  · refine (ho j a L tags c).elim (fun ⟨c1, c2⟩ => ?_) id
    obtain ⟨σ, h1, h2⟩ := h.offered j a L tags (c1.trans c)
    exact ⟨σ, c2.trans h1, ag h2⟩
variable {shown : Γ.View → τ.Id → Option ρ.V} {w : Extra Γ}
theorem Sure.commit (h : Sure bad loc cur b G T opened side S) (sh : Shape loc cur b shown opened w) (hi : ¬ bad i) {a : ρ.At}
    (hm : ρ.Member i a) (hu : ¬ (loc i).used (ρ.ctx a.1)) (δ z : ρ.D) (n : ℕ) (c : Γ.Com)
    (hT : ∀ x, (T' x).isSome → (T x).isSome ∨ x.2.1 = .check ∨ x.2.1 = .commitment c ∧ x.2.2.1 = i ∧ x.2.2.2.2 = (a, (loc i).hist n)) :
    Sure bad (update loc i ((loc i).vow n a c default)) cur (b.act bad i (.commit a δ)).2 G T' opened
      (update side a (update (side a) i z)) S := by
  have no : (loc i).own a = none := by_contra fun o => by
    obtain ⟨⟨h', c', r'⟩, o⟩ := Option.ne_none_iff_exists'.1 o
    exact hu (sh.own _ _ _ _ _ o).2.1
  have keep {j a'} (o : ((loc j).own a').isSome) : ¬ (a' = a ∧ j = i) := fun ⟨e, e'⟩ => by simp [e, e', no] at o
  have e (j) : let l := update loc i ((loc i).vow n a c default) j
      l.got = (loc j).got ∧ ∀ a', l.own a' = if a' = a ∧ j = i then some ((loc i).hist n, c, default) else (loc j).own a' := by
    by_cases k : j = i
    · subst k; simp [Local.vow, update_apply]
    · simp [k]
  have k := later_update (loc := loc) (i := i) (l := (loc i).vow n a c default) fun a' =>
    ⟨fun _ _ r e => ⟨r, (update_of_ne (fun m => keep (by rw [e]; rfl) ⟨m, rfl⟩) ..).trans e, fun _ => rfl⟩, fun _ => id, id⟩
  have sd {j a'} (o : ((loc j).own a').isSome) : update side a (update (side a) i z) a' j = side a' j := by
    by_cases m : a' = a
    · rw [m, update_self, update_of_ne fun m' => keep o ⟨m, m'⟩]
    · rw [update_of_ne m]
  have ag {a' L σ} (x : Agrees bad loc G side S a' L σ) := x.later k subset_rfl (fun _ => sd) fun _ _ _ _ => rfl
  refine ⟨fun j a' o => ?_, tags_later h k fun x hx => (hT x hx).imp id fun m => .inl ?_, fun j a' h' c' r o g => ?_,
    fun v hv => (h.sum v hv).trans (sum_congr rfl fun j hj => ?_), fun j a' L g => ?_, fun j a' L tags m => ?_, h.apart⟩
  · rw [(e j).2] at o
    split_ifs at o with m
    exacts [m.2 ▸ hi, h.good j a' o]
  · rcases m with m | ⟨m1, m2, m3⟩
    · rw [m]; trivial
    · rw [m1, m2, m3]; exact ⟨default, by rw [(e i).2, if_pos ⟨rfl, rfl⟩]⟩
  · rw [(e j).1] at g
    rw [(e j).2, if_neg (keep (sh.got j a' g))] at o
    rw [sd (sh.got j a' g)]
    exact h.prog j a' h' c' r o g
  · have o := sh.got _ _ ((sh.counted ..).2 ((sh.opened v j).1 (hv j hj)).2)
    simp only [Board.act]
    split_ifs
    · rw [put_of_ne _ _ (keep o)]
    · rfl
  · obtain ⟨σ, h1, h2⟩ := h.got j a' L ((e j).1 ▸ g)
    exact ⟨σ, h1, ag h2⟩
  · obtain ⟨σ, h1, h2⟩ := h.offered j a' L tags m
    exact ⟨σ, h1, ag h2⟩
end Common.Channels

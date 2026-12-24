import RimeCapped.Witness.Any.Rounds
/-! # The points of the oracles that a move has read -/
noncomputable section
namespace RimeCapped.Any.Wit
open Classical Finset Function Common Row RimeCapped.Wit
variable {G : Sharing} {α β : Type} {D : Draws G} {O : Ora D} {key : Key G} {P : Plan G} {W W' : World G}

abbrev cell (c : Cell G) : Point G := .inr (.inl c)
abbrev secret (c : Keyed G) : Point G := .inr (.inr c)
variable (O) in
/-- The tag from i to l on the view vw was read. -/
def TagRead (vw : Dig) (i l : Party G) : Prop := cell (.tag vw i l) ∈ O.dom ∧ secret (.tag (min i l) (max i l) (O.C (.tag vw i l))) ∈ O.dom
theorem can_tag {vw i l v} (c : Can O.rel (Code.tag D vw i l) v) : TagRead O vw i l := by
  obtain ⟨_, d, c⟩ := can_bind.1 c
  obtain ⟨rfl, m⟩ := can_ask.1 d
  exact ⟨m, (can_keyed.1 c).2⟩
theorem can_osome {p : Step D α} {f : α → Step D β} {b} (c : Can O.rel (p >>= f).run (some b)) :
    ∃ v, Can O.rel p.run (some v) ∧ Can O.rel (f v).run (some b) := (can_obind.1 c).resolve_left nofun
theorem can_oeach {n} {f : Fin n → Step D α} {v} (c : Can O.rel (each n f).run (some v)) (i) : Can O.rel (f i).run (some (v i)) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    obtain ⟨a, c₁, c⟩ := can_osome (p := f 0) c
    obtain ⟨w, c₂, c⟩ := can_osome (p := each n fun i => f i.succ) c
    cases Option.some.inj (can_opure.1 c)
    exact Fin.cases c₁ (ih c₂) i
variable {s s' : State G} {t : Vec 6 Fq} {gid : Dig} {h : ℕ} {i : Party G} {b : Books G.ρ} {a : Rho × Mat}
theorem can_took {step : Party G → Session G → Step D (β × State G)} {u v} (H : Has s t gid h i u b) (c : Can O.rel (s.take D h step) (some v, s')) :
    Can O.rel (step i u).run (some (v, s')) := by
  rw [State.take, H.session] at c
  obtain ⟨_ | w, d, e⟩ := can_map.1 c <;> cases e
  exact d
theorem reveal_reads {u} (H : Has s t gid h i (.refined u) b) {msg live v} (c : Can O.rel (answer D a key (.reveal h msg live) s) (some v, s')) :
    let mu := O.mu (.of a t) msg
    .inl (take 64 (O.H (PK.of a t).encode) ++ msg) ∈ O.dom ∧ cell (.view3 u.vw mu live) ∈ O.dom ∧
      ∀ l ∈ u.S.honest.erase i, TagRead O (O.C (.view3 u.vw mu live)) i l := by
  rw [answer] at c
  obtain ⟨_, d, c⟩ := can_osome (can_took H c)
  cases (can_need.1 d).trans H.key
  obtain ⟨_, c, -⟩ := can_osome c
  obtain ⟨_, -, c⟩ := can_osome c
  obtain ⟨_, d₁, c⟩ := can_lbind.1 c
  obtain ⟨_, d₂, c⟩ := can_lbind.1 c
  obtain ⟨x, d₃, -⟩ := can_lbind.1 c
  cases (is_digest O _ _).eq _ d₁
  obtain ⟨rfl, m₂⟩ := can_ask.1 d₂
  obtain ⟨_, e₁, d₁⟩ := can_bind.1 d₁
  obtain ⟨_, e₂, -⟩ := can_bind.1 d₁
  refine ⟨(can_hash.1 e₁).1 ▸ (can_hash.1 e₂).2, m₂, fun l hl => ?_⟩
  have := can_each.1 d₃ l
  rw [if_pos hl] at this
  exact can_tag this
/-- A Sign that passes has read the tags that it expects, and they came. -/
theorem sign_reads {u} (H : Has s t gid h i (.revealed u) b) {sds tags v} (c : Can O.rel (answer D a key (.sign h sds tags) s) (some v, s')) :
    ∀ l ∈ u.S.honest.erase i, tags l = O.tagOf u.vw l i ∧ TagRead O u.vw l i := fun l hl => by
  rw [answer] at c
  obtain ⟨_, -, c⟩ := can_osome (can_took H c)
  obtain ⟨_, c, -⟩ := can_osome c
  obtain ⟨_, -, c⟩ := can_osome c
  obtain ⟨_, c, -⟩ := can_osome c
  obtain ⟨_, c, -⟩ := can_osome (f := fun _ => pure ()) c
  have := can_oeach c l
  rw [if_pos hl] at this
  obtain ⟨_, d, e⟩ := can_lbind.1 this
  cases (is_codeTag O ..).eq _ d
  exact ⟨by_contra fun n => by simp [n] at e, can_tag d⟩
/-- A Sign on other tags ends the state. -/
theorem is_untagged {u} (H : Has s t gid h i (.revealed u) b) {sds tags} (e : ¬ ∀ l ∈ u.S.honest.erase i, tags l = O.tagOf u.vw l i) :
    Is O.rel (answer D a key (.sign h sds tags) s) (none, s.moved h i ⟨.gone, b.closed (Ico u.first (u.first + G.ρ.ns)), [], []⟩) := ⟨fun r c => by
  rcases r with ⟨_ | v, s'⟩
  · rw [answer, State.take, H.session] at c
    obtain ⟨_ | w, -, e⟩ := can_map.1 c <;> cases e
    rw [← H.books]; rfl
  · exact absurd (fun l hl => (sign_reads H c l hl).1) e⟩
theorem respond_reads {u ready} (H : Has s t gid h i (.flagged u ready) b) {j r v} (e : ready j = some r)
    (c : Can O.rel (answer D a key (.respond h j) s) (some v, s')) : cell (.mask u.vw j r.2 r.1.c) ∈ O.dom ∧
      ∀ l ∈ u.S.honest.erase i, secret (.mask (min i l) (max i l) (O.C (.mask u.vw j r.2 r.1.c))) ∈ O.dom := by
  rw [answer] at c
  obtain ⟨_, d, c⟩ := can_osome (can_took H c)
  cases (can_need.1 d).trans e
  obtain ⟨_, -, c⟩ := can_osome c
  obtain ⟨_, c, -⟩ := can_lbind.1 c
  obtain ⟨_, d₁, c⟩ := can_bind.1 c
  obtain ⟨_, d₂, -⟩ := can_bind.1 c
  obtain ⟨rfl, m⟩ := can_ask.1 d₁
  refine ⟨m, fun l hl => ?_⟩
  have := can_each.1 d₂ l
  rw [if_pos hl] at this
  exact (can_keyed.1 this).2

variable (O key P) in
/-- If the code f gives a value, Q holds. -/
def Asks (n : Fin G.ρ.T) (f : Crew D (Option α)) (u : Session G) (b : Books G.ρ) (Q : Prop) : Prop :=
  ∀ W v W', W.Has P n u b → Crewed O key P f W (some v) W' → Q
theorem Crewed.asks {f : Fin G.ρ.T → Crew D (Option α)} {u : Fin G.ρ.T → Session G} {b : Fin G.ρ.T → Books G.ρ}
    {r v : Fin G.ρ.T → Option α} {x : Fin G.ρ.T → Next G} {Q : Fin G.ρ.T → Prop}
    (c : Crewed O key P (each _ f) W v W') (H : ∀ n, W.Has P n (u n) (b n)) (A : ∀ n, Acts O key P n (f n) (u n) (b n) (r n) (x n))
    (K : ∀ n, Asks O key P n (f n) (u n) (b n) (Q n)) (n) (hn : (v n).isSome) : Q n := by
  suffices h : ∀ k (e : Fin k → Fin G.ρ.T), Injective e → ∀ W v, (∀ i, W.Has P (e i) (u (e i)) (b (e i))) →
      Crewed O key P (each k fun i => f (e i)) W v W' → ∀ i, (v i).isSome → Q (e i) from h _ id injective_id W v H c n hn
  intro k e inj W v H c
  induction k generalizing W with
  | zero => exact fun i => i.elim0
  | succ k ih =>
    obtain ⟨y, T, c₁, c⟩ := c.bind
    obtain ⟨w, T', c₂, c⟩ := c.bind
    obtain ⟨rfl, rfl⟩ := c.pure
    refine Fin.cases (fun h => ?_) (ih (fun i => e i.succ) (inj.comp (Fin.succ_injective k)) _ w (fun i => ?_) c₂)
    · obtain ⟨z, rfl⟩ := Option.isSome_iff_exists.1 h
      exact K _ _ _ _ (H 0) c₁
    · rw [(A _ _ _ _ (H 0) c₁).2]
      exact (H i.succ).move_ne (inj.ne (Fin.succ_ne_zero i).symm) _
end RimeCapped.Any.Wit

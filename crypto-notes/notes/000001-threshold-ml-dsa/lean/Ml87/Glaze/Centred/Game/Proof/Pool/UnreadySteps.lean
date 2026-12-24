import Ml87.Glaze.Centred.Game.Proof.Pool.UnreadyCalls
-- A copy of `Glaze.Centred.Game.Proof.Pool.UnreadySteps` at the constants of ML-DSA-87.
/-! # Each step has its shape -/
noncomputable section
namespace Glaze.Game.Hybrid.Links
open Common hiding Vec
open Common.Threshold Function Classical
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {α β : Type} (C : Finset (Party Γ.ρ))
variable {C}

theorem Seats.refl (u : Up Γ) : Seats u u u.seats := ⟨rfl, rfl, rfl, fun _ => id⟩
theorem mem_completing {u : Up Γ} {t : LowSt Γ} {i : Party Γ.ρ} {tr tr' : Bytes} {id id' : B32} {lines : Party Γ.ρ → Line} {p : Seat Γ}
    (hp : u.seats i id = some p) (tags : u.lists id = none → t.toss.tags id = none) (htr : u.tr = some tr') {r : Up Γ × LowSt Γ}
    (hr : r ∈ (lawWith (low C) (completing C tr' id p u) t).support) : Closes C (.pool i tr id (.pool2 id' lines)) (u, t) r := by
  rw [completing, lawWith_seq, law_seen, PMF.pure_bind] at hr
  dsimp only at hr
  split at hr
  · rename_i h
    rw [lawWith_seq, law_named, PMF.pure_bind, mem_lawWith_seq] at hr
    obtain ⟨y, hy, hr⟩ := hr
    obtain ⟨tag, T, e, a, b, c⟩ := mem_fix (tags h.1) hy
    rw [mem_lawWith_pure, e] at hr; subst hr
    exact .met hp h.1 h.2.1 h.2.2.choose_spec htr a b c.mp
  · rw [mem_lawWith_pure] at hr; subst hr; exact .unmet hp ‹_›
theorem mem_pooling {Qr : ℕ} {u u₀ : Up Γ} {t : LowSt Γ} {i : Party Γ.ρ} {tr tr' : Bytes} {id : B32} {p : Seat Γ} {x : In₂ Γ}
    (hs : Seated C (u, t)) (hp : u.seats i id = some p) (e : u₀ = { u with tr := some tr' }) (htr : ∀ a, u.tr = some a → tr' = a)
    {r : (Option (Said₂ Γ) × Up Γ) × LowSt Γ} (hr : r ∈ (lawWith (low C) (pooling C i tr' id p u₀ x) t).support) :
    ∃ s₁, Step C Qr (.pool i tr id x) (u, t) s₁ ∧ Closes C (.pool i tr id x) s₁ (r.1.2, r.2) := by
  obtain ⟨P, hP, S⟩ := hs.seat i id p hp
  have seats (u' : Up Γ) (a : u'.lists = u.lists) (b : u'.joins = u.joins) (c : u'.tr = some tr') : Seats u u' u'.seats :=
    ⟨rfl, a, b, fun x h => by rw [c, htr x h]⟩
  have idle {x t'} (h : Reads t t') : Step C Qr x (u, t) (u₀, t') := by subst e; exact .idle (seats _ rfl rfl rfl) h
  have other {s} (h : ∀ id' lines, x ≠ .pool2 id' lines) : Closes C (.pool i tr id x) s s :=
    .other fun _ _ _ _ _ e => by cases e; exact absurd rfl (h _ _)
  cases x
  case pool2 id' lines =>
    simp only [pooling] at hr
    split at hr
    · rename_i h
      obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
      rw [mem_shown (S.names₀.2 (by omega)) (S.made₀.trans (if_pos (by omega))) hy] at hr
      obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hr
      subst e
      have c := mem_completing (i := i) (tr := tr) (id' := id') (lines := lines) (by simp [Up.sit]) (by exact hs.tags id) (by rfl) hw
      exact ⟨_, .pool2 hp h.1 h.2 (by exact seats _ rfl rfl rfl), c⟩
    · obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hr
      exact ⟨_, idle (.refl t), mem_completing (by subst e; exact hp) (by subst e; exact hs.tags id) (by subst e; rfl) hw⟩
  case pool3 id' sd =>
    refine ⟨_, ?_, other nofun⟩
    obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨a₁, b₁⟩ := mem_asks hy
    split at hr
    · rename_i h
      obtain ⟨y₂, hy₂, hr⟩ := mem_lawWith_seq.1 hr
      obtain ⟨y₃, hy₃, hr⟩ := mem_lawWith_seq.1 hr
      obtain ⟨y₄, hy₄, hr⟩ := mem_lawWith_seq.1 hr
      obtain rfl := mem_lawWith_pure.1 hr
      obtain ⟨a₂, b₂⟩ := mem_toss hy₂
      obtain ⟨a₃, b₃⟩ := mem_toss hy₃
      have a := (a₁.trans a₂).trans a₃
      obtain ⟨a₄, b₄⟩ := mem_link (P := P) (a.coins ▸ hP) S.honest S.taken (a.lam ▸ S.lam.trans (if_neg (by omega))) hy₄
      have a' : Reads (t.withLam id i y₃.1) (y₃.2.withLam id i y₃.1) :=
        ⟨a.coins, congrArg (update · _ _) a.lam, a.hidden, a.names, a.made, a.table, a.seen, a.toss, a.tags, a.unready⟩
      subst e
      refine .pool3 hp h.1 rfl (seats _ rfl rfl rfl) (a'.trans a₄)
        (fun l hl => a₄.table _ _ ((a₂.trans a₃).table _ _ (h.2 l hl ▸ b₁ l hl))) (a₄.toss _ _ (a₃.toss _ _ (b₂ nofun)))
        (a₄.toss _ _ (b₃ nofun)) fun P' hP' n hn => ?_
      obtain rfl : P = P' := Option.some.inj (hP.symm.trans hP')
      rw [b₄ n (S.size ▸ hn)]
      funext j; simp only [triple, Coin.link, Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring
    · obtain rfl := mem_lawWith_pure.1 hr; exact idle a₁
  case pool4 id' links =>
    refine ⟨_, ?_, other nofun⟩
    simp only [pooling] at hr
    split at hr
    · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
      rw [mem_shown (S.names₁.2 (by omega)) (S.made₁.trans (if_pos (by omega))) hy]
      subst e; exact .pool4 hp ‹_› (seats _ rfl rfl rfl)
    · obtain rfl := mem_lawWith_pure.1 hr; exact idle (.refl t)
  case pool5 id' sd =>
    refine ⟨_, ?_, other nofun⟩
    obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨a₁, b₁⟩ := mem_asks hy
    split at hr
    · rename_i h
      obtain ⟨y₂, hy₂, hr⟩ := mem_lawWith_seq.1 hr
      obtain ⟨y₃, hy₃, hr⟩ := mem_lawWith_seq.1 hr
      obtain ⟨y₄, hy₄, hr⟩ := mem_lawWith_seq.1 hr
      obtain ⟨y₅, hy₅, hr⟩ := mem_lawWith_seq.1 hr
      obtain ⟨y₆, hy₆, hr⟩ := mem_lawWith_seq.1 hr
      obtain rfl := mem_lawWith_pure.1 hr
      obtain ⟨a₂, b₂⟩ := mem_toss hy₂
      obtain ⟨a₃, b₃⟩ := mem_each Reads.refl Reads.trans (Post := fun (n : Fin p.size) v t => t.toss.table (.weights y₂.1 n) = some v)
        (fun _ _ _ _ h k => k.toss _ _ h) (fun _ _ _ hr => (mem_toss hr).imp_right (· nofun)) _ _ hy₃
      obtain ⟨a₄, b₄⟩ := mem_toss hy₄
      obtain ⟨a₅, -⟩ := mem_members Reads.refl Reads.trans (Post := fun _ _ _ => True) (fun _ _ _ _ _ _ => trivial)
        (f := fun l => keyed (.check id y₄.1 i l)) (fun _ _ _ _ hr => ⟨mem_keyed hr, trivial⟩) _ _ hy₅
      have a := a₁.trans (a₂.trans (a₃.trans (a₄.trans a₅)))
      dsimp only
      rw [mem_made (a.names ▸ S.names₂.2 (by omega)) (a.made ▸ S.made₂.trans (if_neg (by omega))) hy₆]
      subst e
      exact .pool5 hp h.1 (seats _ rfl rfl rfl) a (fun l hl => (a₂.trans (a₃.trans (a₄.trans a₅))).table _ _ (h.2 l hl ▸ b₁ l hl))
        ((a₃.trans (a₄.trans a₅)).toss _ _ (b₂ nofun)) (fun n hn => by simp [(a₄.trans a₅).toss _ _ (b₃ ⟨n, hn⟩)])
        (by simp [a₅.toss _ _ (b₄ nofun)])
    · obtain rfl := mem_lawWith_pure.1 hr; exact idle a₁
  case pool6 id' commits =>
    refine ⟨_, ?_, other nofun⟩
    simp only [pooling] at hr
    split at hr
    · rename_i h
      obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
      rw [mem_shown (S.names₂.2 (by omega)) (S.made₂.trans (if_pos (by omega))) hy]
      subst e; exact .pool6 hp h.1 h.2 (seats _ rfl rfl rfl)
    · obtain rfl := mem_lawWith_pure.1 hr; exact idle (.refl t)
  case pool7 id' o =>
    refine ⟨_, ?_, other nofun⟩
    obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨a₁, b₁⟩ := mem_asks hy
    split at hr
    · rename_i h
      have a : Reads t (y.2.1, y.2.keys, y.2.sec, { y.2.toss with unready := t.toss.unready }) :=
        ⟨a₁.coins, a₁.lam, a₁.hidden, a₁.names, a₁.made, a₁.table, a₁.seen, a₁.toss, a₁.tags, fun e => e⟩
      split at hr
      · rw [lawWith_seq, law_named, PMF.pure_bind, lawWith_seq, law_ready, PMF.pure_bind] at hr
        obtain rfl := mem_lawWith_pure.1 hr
        subst e
        refine .pool7 hp h.1 le_rfl (seats _ rfl rfl rfl) a fun un => un.imp a₁.unready fun k => ⟨?_, o, fun l hl => h.2 l hl ▸ b₁ l hl, ‹_›⟩
        rwa [named, a₁.coins, a₁.tags] at k
      · obtain rfl := mem_lawWith_pure.1 hr
        subst e; exact .pool7 hp h.1 (by omega) (seats _ rfl rfl rfl) a fun un => .inl (a₁.unready un)
    · obtain rfl := mem_lawWith_pure.1 hr; exact idle a₁
  all_goals obtain rfl := mem_lawWith_pure.1 hr; exact ⟨_, idle (.refl t), other nofun⟩
theorem mem_asking {Qa Qr : ℕ} {u : Up Γ} {t : LowSt Γ} {i : Party Γ.ρ} {sent : Party Γ.ρ → Option Four} {x : Ask Γ} {x' : Mid Γ}
    (hs : Seated C (u, t)) (hi : i ∉ C) {r : (x.Ans × Up Γ) × LowSt Γ}
    (hr : r ∈ (lawWith (low C) (asking C Qa Qr i sent x u) t).support) : Step C Qr x' (u, t) (r.1.2, r.2) := by
  have idle {t'} (h : Reads t t') : Step C Qr x' (u, t) (u, t') := .idle (.refl u) h
  unfold asking at hr
  split at hr
  · rename_i id S B
    split at hr
    · rename_i h
      obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
      rcases mem_take hy with ⟨a, b⟩ | ⟨P, hP, rfl, rfl, a, b, c, v, hv, e⟩
      · rw [a, b] at hr; obtain rfl := mem_lawWith_pure.1 hr; exact idle (.refl t)
      obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 c
      rw [hw, e] at hr
      obtain ⟨y₂, hy₂, hr⟩ := mem_lawWith_seq.1 hr
      obtain rfl := mem_lawWith_pure.1 hr
      have keep {n l} {s s' : LowSt Γ} (k : Reads s s') (h : padAt s.keys id i n l ≠ none) : padAt s'.keys id i n l ≠ none := by
        obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 h
        rw [padAt, k.hidden _ _ hw]; nofun
      obtain ⟨a₂, b₂⟩ := mem_each Reads.refl Reads.trans
        (Post := fun (n : Fin (P.order.size)) _ t => ∀ l ∈ P.set.erase i, l ∉ C → padAt t.keys id i n l ≠ none)
        (fun _ _ _ _ h k l a b => keep k (h l a b)) (fun n s r hr => mem_members Reads.refl Reads.trans
          (Post := fun l _ t => l ∉ C → padAt t.keys id i n l ≠ none) (fun _ _ _ _ h k b => keep k (h b)) (fun l hl s r hr => by
            split at hr
            · exact ⟨mem_keyed hr, fun b => absurd ‹_› b⟩
            · obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hr
              exact (mem_touch hw).imp_right fun h b => h (ne_of_mem_erase hl).symm hi b) s r hr) _ _ hy₂
      refine .join hi hP a b hv h.2 a₂ fun n hn l hl => b₂ ⟨n, hn⟩ l ?_ (mem_sdiff.1 (mem_of_mem_erase hl)).2
      exact mem_erase.2 ⟨ne_of_mem_erase hl, (mem_sdiff.1 (mem_of_mem_erase hl)).1⟩
    · obtain rfl := mem_lawWith_pure.1 hr; exact idle (.refl t)
  rcases hp : u.seats i x.pool with _ | p <;> cases x <;> simp only [hp] at hr
  case h_2.some.enter id e _ =>
    obtain ⟨P, hP, S⟩ := hs.seat i id p hp
    split at hr
    · obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
      rw [(mem_lawWith_sample.1 hy).2] at hr
      obtain ⟨y₂, hy₂, hr⟩ := mem_lawWith_seq.1 hr
      rw [mem_made (S.names₀.2 (by omega)) (S.made₀.trans (if_neg (by omega))) hy₂] at hr
      obtain ⟨y₃, hy₃, hr⟩ := mem_lawWith_seq.1 hr
      obtain rfl := mem_lawWith_pure.1 hr
      dsimp only
      rw [mem_made (by exact S.names₁.2 (by omega)) (by
        simpa [LowSt.withMade, LowSt.sec] using S.made₁.trans (if_neg (by omega))) hy₃]
      exact .enter (own := (y.1.1, y₂.1, y₃.1)) hp ‹_› ⟨rfl, rfl, rfl, fun _ h => h⟩
    · obtain rfl := mem_lawWith_pure.1 hr; exact idle (.refl t)
  case h_2.some.twist =>
    split at hr
    · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr; exact idle (mem_oracle hy)
    · obtain rfl := mem_lawWith_pure.1 hr; exact idle (.refl t)
  case h_2.some.share =>
    split at hr
    · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr; exact idle (mem_share hy)
    · obtain rfl := mem_lawWith_pure.1 hr; exact idle (.refl t)
  case h_2.some.prove =>
    split at hr
    · obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
      obtain ⟨y₂, hy₂, hr⟩ := mem_lawWith_seq.1 hr
      obtain rfl := mem_lawWith_pure.1 hr
      refine .idle ?_ ((mem_oracle hy).trans (mem_share hy₂))
      dsimp only; split <;> exact ⟨rfl, rfl, rfl, fun _ h => h⟩
    · obtain rfl := mem_lawWith_pure.1 hr; exact idle (.refl t)
  case h_2.some.check =>
    split at hr
    · generalize sent _ = o at hr
      cases o
      · obtain rfl := mem_lawWith_pure.1 hr; exact idle (.refl t)
      · obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
        obtain rfl := mem_lawWith_pure.1 hr; exact idle (mem_oracle hy)
    · obtain rfl := mem_lawWith_pure.1 hr; exact idle (.refl t)
  all_goals obtain rfl := mem_lawWith_pure.1 hr; exact idle (.refl t)
theorem step_of_low {Qa Qr : ℕ} {x : Mid Γ} {u : Up Γ} {t : LowSt Γ} (hs : Seated C (u, t)) {r : (x.Ans × Up Γ) × LowSt Γ}
    (hr : r ∈ (lawWith (low C) (upper C Qa Qr x u) t).support) : ∃ s₁, Step C Qr x (u, t) s₁ ∧ Closes C x s₁ (r.1.2, r.2) := by
  have idle {t'} (h : Reads t t') : Step C Qr x (u, t) (u, t') := .idle (.refl u) h
  cases x
  case pool i tr id x =>
    simp only [upper] at hr
    rcases hp : u.seats i id with _ | p
    · have : r = ((none, u), t) := by
        rw [hp] at hr; split at hr <;> exact mem_lawWith_pure.1 hr
      subst this
      exact ⟨_, idle (.refl t), .other fun _ _ _ _ _ e => by cases e; exact hp⟩
    · obtain ⟨P, -, S⟩ := hs.seat i id p hp
      rw [if_pos S.honest, hp] at hr
      exact mem_pooling hs hp rfl (fun a h => by simp [h]) hr
  all_goals refine ⟨_, ?_, .other nofun⟩
  case ora | key | mask => obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr; exact idle (mem_keyed hy)
  case ora₂ => obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr; exact idle (mem_oracle hy)
  case ideal c x =>
    simp only [upper] at hr
    split at hr
    · rename_i h
      split at hr
      · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
        rcases mem_make hy with e | ⟨a, P, b, e⟩ <;> simp only [e]
        exacts [idle (.refl t), .make a b]
      · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
        rcases mem_take hy with ⟨-, e⟩ | ⟨P, hP, -, -, -, -, -, v, hv, e⟩ <;> simp only [e]
        exacts [idle (.refl t), .take (h _ rfl) hP hv]
      · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
        dsimp only
        rw [(mem_lawWith_sample.1 hy).2]
        exact .idle ⟨rfl, rfl, rfl, fun _ h => h⟩ (.refl _)
    · obtain rfl := mem_lawWith_pure.1 hr; exact idle (.refl t)
  case ask i sent x =>
    simp only [upper] at hr
    split at hr
    · exact mem_asking hs ‹_› hr
    · obtain rfl := mem_lawWith_pure.1 hr; exact idle (.refl t)
  all_goals obtain rfl := mem_lawWith_pure.1 hr; exact idle (.refl t)
variable (C) in
theorem step_of_mem {Qa Qr : ℕ} {x : Mid Γ} {s : St Γ} (hs : Seated C s) {r : x.Ans × St Γ}
    (hr : r ∈ (lateFlat C Qa Qr true true true x s).support) : ∃ s₁, Step C Qr x s s₁ ∧ Closes C x s₁ r.2 := by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact step_of_low hs hy

end Glaze.Game.Hybrid.Links

import Freshet.Dealing.Witness.Coordinator.Votes
import Freshet.Dealing.Proof.Vouch
/-! # Vouches, signatures and the end of a run -/
noncomputable section
namespace Freshet.Dealing.Witness.Coordinator
open Common ShortLived Classical Finset Function

variable {G : Setting} {α β τ : Type} {g : Oracles G} {a : Rho × Mat} {κ : Fin G.U} {b₀ : State G}
theorem Leads.run_bind {p : Code G α} {s s' : State G} {x : α} (h₁ : Leads g a p s x s') {h : Lower G τ} (hh : Thru h)
    (f : α → Code G β) (t : τ) : run g a h (p >>= f) s t = run g a h (f x) s' t := by
  rw [Coordinator.run_bind, h₁ τ h hh, PMF.pure_bind]

/-! ## Vouches -/
theorem vouch_phase {D : Party G → Prop} {P : Party G → Process G} {k : Fin G.K} {t : Vec 6 Fq} {tab : Dig} {ent : Entries G}
    (hP : ∀ l, (P l).keys k = some t ∧ (P l).table = some (tab, ent)) {s : State G} (hs : Was κ D P s b₀) :
    ∃ s', Leads g a (tellAll κ (.vouch k)) s () s' ∧ Was κ D P s' b₀ ∧
      ∀ l ∉ G.C, (l, G.str (PK.of a t) (List.ofFn tab ++ G.terms κ k)) ∈ s'.vouched := by
  obtain ⟨s', h₁, h₂, h₃⟩ := Leads.each (g := g) (a := a) (n := G.N) (f := fun l => call (Move.ask κ l (.vouch k)))
    (v := fun l => if l ∈ G.C then none else some ()) (fun m s => Was κ D P s b₀ ∧ ∀ l ∉ G.C, l.val < m →
      (l, G.str (PK.of a t) (List.ofFn tab ++ G.terms κ k)) ∈ s.vouched)
    (fun l s ⟨hs, hv⟩ => by
      by_cases hl : l ∈ G.C
      · refine ⟨s, (Leads.ask_corrupt hl).congr (if_pos hl).symm, hs, fun j hj e => hv j hj ?_⟩
        have : j.val ≠ l.val := fun e => hj (Fin.ext e ▸ hl)
        omega
      · have e : fixed g (act s κ l a (.vouch k)) = .pure (some (),
            { s with vouched := (l, G.str (PK.of a t) (List.ofFn tab ++ G.terms κ k)) :: s.vouched }) := by
          simp only [act, hs.proc l hl, (hP l).1, (hP l).2]; rfl
        refine ⟨_, (Leads.ask hl e).congr (if_neg hl).symm, ⟨hs.dealt, hs.proc, hs.other, hs.away⟩, fun j hj e => ?_⟩
        by_cases ej : j = l
        · subst ej; exact List.mem_cons_self
        · have : j.val ≠ l.val := fun e' => ej (Fin.ext e')
          exact List.mem_cons_of_mem _ (hv j hj (by omega)))
    ⟨hs, fun _ _ e => absurd e (Nat.not_lt_zero _)⟩
  exact ⟨s', h₁.map _, h₂, fun l hl => h₃ l hl l.isLt⟩
/-- **The vouches.** Honest parties sign the string that they vouched for, and corrupt ones give nothing. -/
theorem supp_vouches {D : Party G → Prop} {P : Party G → Process G} {k : Fin G.K} {t : Vec 6 Fq} {tab : Dig} {ent : Entries G}
    (hP : ∀ l, (P l).keys k = some t ∧ (P l).table = some (tab, ent)) {s : State G} (hs : Was κ D P s b₀) {m : Bytes}
    (hm : m = G.str (PK.of a t) (List.ofFn tab ++ G.terms κ k)) (bad : G.Γ.Sig) {h : Lower G τ} (hh : Thru h)
    (Q : Party G → Option G.Γ.Sig → Prop) (I : ℕ → τ → Prop)
    (step : ∀ l ∉ G.C, ∀ u, I l.val u → ∀ r ∈ (fixed g (h (.inr (l, m)) u)).support, Q l r.1 ∧ I (l.val + 1) r.2)
    (skip : ∀ l ∈ G.C, ∀ u, I l.val u → I (l.val + 1) u) (u : τ) (hu : I 0 u) (F : (Party G → G.Γ.Sig) → β) :
    ∀ r ∈ (run g a h (vouches κ k m bad >>= fun σ => pure (F σ)) s u).support, ∃ σ : Party G → Option G.Γ.Sig,
      r.1.1 = F (fun l => (σ l).getD bad) ∧ (∀ l ∈ G.C, σ l = none) ∧ (∀ l ∉ G.C, Q l (σ l)) ∧ I G.N r.2 ∧
      Was κ D P r.1.2 b₀ ∧ ∀ l ∉ G.C, (l, m) ∈ r.1.2.vouched := by
  obtain ⟨s', h₁, h₂, h₃⟩ := vouch_phase (g := g) (a := a) hP hs
  rw [← hm] at h₃
  intro r hr
  unfold vouches at hr
  rw [LawfulMonad.bind_assoc, h₁.run_bind hh, LawfulMonad.bind_assoc, run_bind, PMF.mem_support_bind_iff] at hr
  obtain ⟨r₁, e₁, hr⟩ := hr
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
  obtain ⟨b₁, b₂, b₃⟩ := supp_each (s := s') (f := fun l : Party G => (call (Move.sign l m) : Code G (Option G.Γ.Sig)))
    (fun l σ => (l ∈ G.C → σ = none) ∧ (l ∉ G.C → Q l σ)) I (fun l u hu r hr => by
      rw [run_call] at hr
      by_cases hl : l ∈ G.C
      · simp only [host, if_neg (show ¬ s'.MaySign l m from fun c => c.1 hl)] at hr
        obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
        exact ⟨rfl, ⟨fun _ => rfl, fun c => absurd hl c⟩, skip l hl u hu⟩
      · simp only [host, if_pos (show s'.MaySign l m from ⟨hl, .inl (h₃ l hl)⟩), serve_map, serve_call,
          ShortLived.Witness.fixed_map, PMF.mem_support_bind_iff] at hr
        obtain ⟨y, hy, hr⟩ := hr
        obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
        exact ⟨rfl, ⟨fun c => absurd c hl, fun _ => (step l hl u hu y hy).1⟩, (step l hl u hu y hy).2⟩) u hu r₁ e₁
  exact ⟨r₁.1.1, rfl, fun l hl => (b₂ l).1 hl, fun l hl => (b₂ l).2 hl, b₃, b₁ ▸ h₂, b₁ ▸ h₃⟩

/-! ## The game -/
theorem mem_fixed_each {Z : Type} {V : Z → Type} {g : (z : Z) → V z} {n : ℕ} {f : Fin n → Prog Z V α} {v : Fin n → α}
    (h : v ∈ (fixed g (each n f)).support) (i : Fin n) : v i ∈ (fixed g (f i)).support := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [each_succ, fixed_bind', PMF.mem_support_bind_iff] at h
    obtain ⟨x, hx, h⟩ := h
    rw [fixed_bind', PMF.mem_support_bind_iff] at h
    obtain ⟨w, hw, h⟩ := h
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 h
    exact Fin.cases hx (fun j => ih hw j) i
theorem fixed_hash (g : Oracles G) (p : P α) : fixed g (p.via fun x => (read (.h x) : O G Out)) = fixed (fun x => g (.h x)) p :=
  fixed_via' g (fun _ => rfl) p
/-- The challenger's answers, as a host with no state. -/
def still (sk : Party G → G.Γ.SK) : Lower G Unit := fun x t => (·, t) <$> below sk x
theorem thru_still (sk : Party G → G.Γ.SK) : Thru (still sk) := fun _ _ => rfl
theorem mem_still {sk : Party G → G.Γ.SK} {l : Party G} {m : Bytes} {u : Unit} {r : Option G.Γ.Sig × Unit}
    (hr : r ∈ (fixed g (still sk (.inr (l, m)) u)).support) :
    r.1 ∈ (fixed (fun x => g (.h x)) (G.Γ.sign (sk l) m)).support := by
  rw [still, ShortLived.Witness.fixed_map, PMF.mem_support_bind_iff] at hr
  obtain ⟨y, hy, hr⟩ := hr
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
  rwa [← fixed_hash]
theorem mem_game {𝒜 : Adversary G} {e : Ending G} (he : e ∈ (fixed g (game 𝒜)).support) :
    ∃ k : Party G → G.Γ.PK × G.Γ.SK, (∀ i, k i ∈ (fixed (fun x => g (.h x)) G.Γ.keygen).support) ∧ e.pub = (fun i => (k i).1) ∧
      ((e.F, e.s), ()) ∈ (run g e.a (still fun i => (k i).2) (𝒜 (e.a, e.pub)) .empty ()).support ∧
      e.ok ∈ (fixed g (passes e.a e.pub e.F)).support := by
  unfold game at he
  rw [fixed_bind', PMF.mem_support_bind_iff] at he
  obtain ⟨a, -, he⟩ := he
  unfold play at he
  rw [fixed_bind', PMF.mem_support_bind_iff] at he
  obtain ⟨k, hk, he⟩ := he
  rw [fixed_bind', PMF.mem_support_bind_iff] at he
  obtain ⟨r, hr, he⟩ := he
  rw [fixed_bind', PMF.mem_support_bind_iff] at he
  obtain ⟨ok, hok, he⟩ := he
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 he
  refine ⟨k, fun i => by rw [← fixed_hash]; exact mem_fixed_each hk i, rfl, ?_, hok⟩
  unfold run still
  rw [serve_still, ShortLived.Witness.fixed_map, PMF.mem_support_bind_iff]
  exact ⟨r, hr, (PMF.mem_support_pure_iff _ _).2 rfl⟩
theorem passes_ok {pub : Keys G} {F : Forgery G} {ok : Prop} (h : ok ∈ (fixed g (passes a pub F)).support)
    (card : ∀ n, F.who n ∉ G.C →
      fixed (fun x => g (.h x)) (G.Γ.verify (pub (F.who n)) (G.str F.pk F.terms) (F.vouches n)) = .pure True)
    (acc : fixed g (accepts (fun x => (read (.h x) : O G Out)) 55 F.pk (Core.formatted F.salt F.M) F.sig) = .pure True)
    (cov : G.covers F.terms (G.view F.M)) (hA : F.pk.A = a.2) : ok := by
  unfold passes at h
  rw [fixed_bind', PMF.mem_support_bind_iff] at h
  obtain ⟨c, hc, h⟩ := h
  rw [fixed_then acc] at h
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 h
  refine ⟨fun n hn => ?_, cov, fun _ => hA, trivial⟩
  have := mem_fixed_each hc n
  rw [fixed_hash, card n hn] at this
  exact of_eq_true ((PMF.mem_support_pure_iff _ _).1 this)
theorem sure_of {𝒜 : Adversary G} {E : Ending G → Prop} (h : ∀ g : Oracles G, ∀ e ∈ (fixed g (game 𝒜)).support, E e) :
    chance 𝒜 E = 1 := by
  refine ShortLived.Witness.sure _ fun g => ?_
  have hs : ∀ x ∈ (fixed g (E <$> game 𝒜)).support, x = True := fun x hx => by
    rw [ShortLived.Witness.fixed_map, PMF.mem_support_bind_iff] at hx
    obtain ⟨e, he, hx⟩ := hx
    rw [(PMF.mem_support_pure_iff _ _).1 hx]; exact eq_true (h g e he)
  have h1 : fixed g (E <$> game 𝒜) True = 1 := (PMF.apply_eq_one_iff _ _).2 (Set.Subset.antisymm hs fun x hx => by
    obtain ⟨y, hy⟩ := PMF.support_nonempty (fixed g (E <$> game 𝒜))
    rw [Set.mem_singleton_iff.1 hx, ← hs y hy]; exact hy)
  ext x
  by_cases e : x = True
  · rw [e, h1, PMF.pure_apply_self]
  · rw [PMF.pure_apply_of_ne _ _ e]; exact (PMF.apply_eq_zero_iff _ _).2 fun c => e (hs x c)
theorem never_of {p : O G Prop} (h : ∀ g : Oracles G, ∀ x ∈ (fixed g p).support, ¬ x) :
    (lazy Point.law p (fun _ => none) True).toReal = 0 := by
  have := averaged (Point G) Prop Unit Point.Ans Point.law p (.ret ()) ind (fun _ => 0) fun g =>
    (mean_le (fixed g p) fun x hx => (ind_neg (h g x hx)).le).trans zero_le
  have e : lazy Point.law p (fun _ => none) True = 0 := le_antisymm (((mean_ind_true _).symm.le.trans this).trans (by simp)) zero_le
  rw [e]; rfl
end Freshet.Dealing.Witness.Coordinator

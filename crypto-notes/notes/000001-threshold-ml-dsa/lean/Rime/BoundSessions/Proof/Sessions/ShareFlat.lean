import Rime.BoundSessions.Proof.Sessions.ShareFlatSim
import Rime.BoundSessions.Proof.Sessions.ShareInv
open Common Common.Hop Rime.BoundSessions.Masked
noncomputable section
namespace Rime.BoundSessions.Share.Mk
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Masked (Wraps)
open Rime.BoundSessions.Share.Masked (Req)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {α β : Type}
abbrev Signs (ρ : Row) (W : World ρ.n) := List (Fin ρ.n × Tok ρ × Session ρ W × (Fin ρ.n → Wraps ρ))
variable (G : Group (Gs ρ W))
def Picked (K : Kept ρ W) (T : Tb ρ W) (c : Session ρ W) (o : Fin ρ.n → Wraps ρ) (p : Fin ρ.K → Option Pick) (X : Dig) : Prop :=
  (Low.s (.challenges c.ssid (cts p)), X) ∈ K.log ∧ ∀ g : Table ρ W, Agrees T g → p = picksAt g.f G c (∑ j, o j)
def Named (K : Kept ρ W) (T : Tb ρ W) (a : Dig × Fin ρ.K) (lab : Dig) (H : Finset (Fin ρ.n)) : Prop := ∃ i t c o p X,
  (i, t, c, o) ∈ K.signed ∧ c.ssid = a.1 ∧ H = c.S.1 \ W.C ∧ Picked G K T c o p X ∧ (Low.s (.mask X a.2), lab) ∈ K.log
def Known (K : Kept ρ W) (T : Tb ρ W) (σ : Sent ρ) : Prop :=
  ∃ Λ, Tie T σ Λ ∧ ∀ a lab H, Λ a = some (lab, H) → Named G K T a lab H
def Who (l : Signs ρ W) (i : Fin ρ.n) (ct : Dig) : Prop := ∃ t c o, (i, t, c, o) ∈ l ∧ c.ssid = ct
variable {G} {K K' : Kept ρ W} {T T' : Tb ρ W} {σ : Sent ρ}
theorem Picked.mono {c o p X} (h : Picked G K T c o p X) (l : K.log ⊆ K'.log) (x : Common.Ext T T') : Picked G K' T' c o p X :=
  ⟨l h.1, fun g a => h.2 g (x.agrees a)⟩
theorem Named.mono {a lab H} (h : Named G K T a lab H) (s : K.signed ⊆ K'.signed) (l : K.log ⊆ K'.log) (x : Common.Ext T T') :
    Named G K' T' a lab H := by
  obtain ⟨i, t, c, o, p, X, m, e, e', y, z⟩ := h; exact ⟨i, t, c, o, p, X, s m, e, e', y.mono l x, l z⟩
theorem Known.mono (h : Known G K T σ) (s : K.signed ⊆ K'.signed) (l : K.log ⊆ K'.log) (x : Common.Ext T T')
    (e : ∀ y, T'.at y = T.at y) : Known G K' T' σ := by
  obtain ⟨Λ, t, n⟩ := h
  exact ⟨Λ, ⟨by simpa only [e] using t.sum, by simpa only [e] using t.owner⟩, fun a lab H y => (n a lab H y).mono s l x⟩
variable (G) (i : Fin ρ.n) (E : PieceSet (Gs ρ W) → Pair) (k : Fin ρ.n → Key) (t : Tok ρ) (c : Session ρ W) (o : Fin ρ.n → Wraps ρ)
  (old : Signs ρ W)
def Inside (n : ℕ) : Cond ρ W := fun K T σ => K.signed = (i, t, c, o) :: old ∧ Known G K T σ ∧
  (∀ a j, (σ a j).isSome → Who K.signed j a.1) ∧ ∀ m : Fin ρ.K, n ≤ m → (σ (c.ssid, m) i).isSome → Who old i c.ssid
variable {G i t c o old}
theorem Inside.calm {n} {p : LK ρ W α} (h : Calm p) (x : Inside G i t c o old n K T σ) :
    ∀ r ∈ (run (p K) T).support, Inside G i t c o old n r.1.2 r.2 σ := fun r hr =>
  have l := leaves_of_path (h.later K) r hr
  ⟨l.1.trans x.1, x.2.1.mono (l.1 ▸ fun _ y => y) l.2 (grows _ _ r hr) (at_keeps (h.calls K) r hr), l.1 ▸ x.2.2.1, x.2.2.2⟩
theorem look_mem {μ : Masking ρ W} {x : Pt ρ W} (h : ∀ K : Kept ρ W, K.written x = false) :
    ∀ r ∈ (run (look (masked μ) x K) T).support, (Low.s x, mark x r.1.1) ∈ r.1.2.log :=
  leaves_of_path (P := fun r : x.Ans × Kept ρ W => (Low.s x, mark x r.1) ∈ r.2.log)
    (leaves_map _ fun _ => by simp [h, Kept.note])
theorem fit {p X lab} {m : Fin ρ.K} {Λ} (x : Inside G i t c o old m K T σ) (y : Picked G K T c o p X)
    (z : (Low.s (.mask X m), lab) ∈ K.log) (d : ¬ Doomed G K T) (n : ∀ a lab H, Λ a = some (lab, H) → Named G K T a lab H) :
    Fit σ Λ i (c.ssid, m) lab (c.S.1 \ W.C) := by
  simp only [Doomed, not_forall, not_not] at d
  obtain ⟨s, T', l, e, hG, I, A⟩ := d
  obtain ⟨g, hg⟩ := exists_agrees (Low.law true) T'
  have I := I g hg
  have U := (I.named G hG).2.2.2.2
  have sg : s.kept.signed = (i, t, c, o) :: old := l.1.trans x.1
  have me : (i, t, c, o) ∈ s.kept.signed := sg ▸ List.mem_cons_self
  have op := (U.signed _ _ _ _ me).1
  have tr {z u u'} (h : (z, u) ∈ K.log) (h' : (z, u') ∈ K.log) : u = u' := (I.true _ (l.2 h)).trans (I.true _ (l.2 h')).symm
  refine ⟨by_contra fun h => ?_, mem_sdiff.2 ⟨(U.opened _ _ _ op).2.2.1, (U.opened _ _ _ op).2.2.2.1⟩, fun a H h => ?_, fun l' H h => ?_⟩
  · obtain ⟨t', c', o', w, e'⟩ := x.2.2.2 m le_rfl (Option.isSome_iff_ne_none.2 h)
    obtain ⟨rfl, -⟩ := U.once A (U.signed _ _ _ _ (sg ▸ List.mem_cons_of_mem _ w)).1 op e'
    have := U.signedOnce
    rw [sg, List.map_cons, List.nodup_cons] at this
    exact this.1 (List.mem_map.2 ⟨_, w, rfl⟩)
  · obtain ⟨_, _, c', _, p', X', -, e₁, -, y', z'⟩ := n a lab H h
    have := A _ (l.2 z') _ (l.2 z) rfl
    simp only [Low.s.injEq, Point.mask.injEq] at this
    obtain ⟨rfl, e₂⟩ := this
    have := A _ (l.2 y'.1) _ (l.2 y.1) rfl
    simp only [Low.s.injEq, Point.challenges.injEq] at this
    exact Prod.ext (e₁.symm.trans this.1) e₂
  · obtain ⟨_, _, c', o', p', X', w, e₁, rfl, y', z'⟩ := n _ l' H h
    have w := l.1 ▸ w
    obtain ⟨eS, eμ, es, -⟩ := U.content A (U.signed _ _ _ _ w).1 op e₁
    obtain rfl := U.pads A w me e₁
    obtain rfl : p' = p := by
      rw [y'.2 g (e.agrees hg), y.2 g (e.agrees hg)]; funext j; simp only [picksAt, eμ, es]
    obtain rfl : X' = X := tr (by simpa only [show c'.ssid = c.ssid from e₁] using y'.1) y.1
    exact ⟨tr z' z, by rw [eS]⟩
theorem judge_mask (p X lab v) (m : Fin ρ.K) : Judge G
    (fun K T σ => (Inside G i t c o old m K T σ ∧ Picked G K T c o p X) ∧ (Low.s (.mask X m), lab) ∈ K.log)
    (inner i c.S (c.ssid, m) lab v) (summed i c.S (c.ssid, m) lab v)
    fun _ K T σ => Inside G i t c o old (m + 1) K T σ ∧ Picked G K T c o p X := by
  refine .alive (reads_inner ..) fun K T σ F F' ⟨⟨⟨x, y⟩, z⟩, d⟩ _ l => ?_
  obtain ⟨Λ, tie, n⟩ := x.2.1
  have me : (i, t, c, o) ∈ K.signed := x.1 ▸ List.mem_cons_self
  refine mask_le v K tie (fit x y z d n) fun u T' e tie' => l _ _ _ _ ⟨⟨x.1, ⟨_, tie', fun a l' H h => ?_⟩, fun a j h => ?_,
    fun m' lt h => x.2.2.2 m' (by omega) ?_⟩, y.mono (fun _ h => h) e⟩
  · by_cases ea : a = (c.ssid, m)
    · subst ea; rw [update_self] at h; cases h
      exact ⟨i, t, c, o, p, X, me, rfl, rfl, y.mono (fun _ h => h) e, z⟩
    · rw [update_of_ne ea] at h; exact (n a l' H h).mono (fun _ h => h) (fun _ h => h) e
  · by_cases ea : a = (c.ssid, m)
    · subst ea; rw [update_self] at h
      by_cases ej : j = i
      · exact ⟨t, c, o, ej ▸ me, rfl⟩
      · rw [update_of_ne ej] at h; exact x.2.2.1 _ j h
    · rw [update_of_ne ea] at h; exact x.2.2.1 a j h
  · rwa [update_of_ne fun e => by have := congrArg (·.2.val) e; dsimp only at this; omega] at h
theorem judge_shares (p X u) : Judge G (fun K T σ => Inside G i t c o old 0 K T σ ∧ Picked G K T c o p X)
    (shares i E k inner c t p X u) (shares i E k summed c t p X u)
    fun _ K T σ => Inside G i t c o old ρ.K K T σ ∧ Picked G K T c o p X := by
  refine .each (b := ρ.n) (fun n K T σ => Inside G i t c o old n K T σ ∧ Picked G K T c o p X) (fun j => ?_) fun j => ?_
  · cases p j with
    | none => exact .pure _ _
    | some x => rw [Option.elim_some]; exact reads_share i E k reads_inner c t X (u j) j x.c
  have skip : Judge G (fun K T σ => Inside G i t c o old j K T σ ∧ Picked G K T c o p X) (pure (none : Option (Vec 5 Fq))) (pure none)
      fun _ K T σ => Inside G i t c o old (j + 1) K T σ ∧ Picked G K T c o p X :=
    .pure _ fun K T σ x => ⟨⟨x.1.1, x.1.2.1, x.1.2.2.1, fun m h => x.1.2.2.2 m (by omega)⟩, x.2⟩
  cases p j with
  | none => exact skip
  | some x =>
    rw [Option.elim_some, Option.elim_some]; unfold share; dsimp only; split_ifs
    · refine .bind (b := ρ.n + 0) (p := look (masked inner) _) (p' := look (masked inner) _) (.calm (.look _) fun K T σ y r hr => ?_)
        (fun lab => (judge_mask p X lab _ j).bind (b := 0) (f := fun z => pure (some z)) (f' := fun z => pure (some z))
          (fun _ => .pure _ fun _ _ _ y => y) fun _ => .pure _ _) fun _ => (reads_inner i c.S (c.ssid, j) _ _).map _
      exact ⟨⟨y.1.calm (.look _) r hr, y.2.mono (leaves_of_path ((Calm.look _).later K) r hr).2 (grows _ _ r hr)⟩,
        look_mem (x := .mask X j) (fun _ => rfl) r hr⟩
    · exact skip
theorem judge_rest (s : Link ρ W) : Judge G (Inside G i t c o old 0) (rest G i E k inner s t c o) (rest G i E k summed s t c o)
    fun _ K T σ => Known G K T σ ∧ ∀ a j, (σ a j).isSome → Who K.signed j a.1 := by
  have R (p X u) := reads_shares i E k reads_inner c t p X u
  refine .bind (b := ρ.K * ρ.n) (Q := fun p K T σ => Inside G i t c o old 0 K T σ ∧
    ∀ g : Table ρ W, Agrees T g → p = picksAt g.f G c (∑ j, o j)) (.calm (.onF _) fun K T σ x r hr =>
      ⟨x.calm (.onF _) r hr, fun g a => ?_⟩) (fun p => ?_) fun p => ?_
  · have := fixed_path hr a
    rw [fixed_onF g (fun _ => rfl) (noDraw_picks noDraw_call ..), PMF.mem_support_pure_iff, eval_picks] at this
    simp only [eval_call] at this; rw [this]
  · split_ifs
    · refine .bind (b := ρ.K * ρ.n) (Q := fun X K T σ => Inside G i t c o old 0 K T σ ∧ Picked G K T c o p X)
        (.calm (.look _) fun K T σ x r hr => ⟨x.1.calm (.look (μ := inner) (.challenges c.ssid (cts p))) r hr, look_mem (x := .challenges c.ssid (cts p)) (fun _ => rfl) r hr,
          fun g a => x.2 g ((grows _ _ r hr).agrees a)⟩) (fun X => .bind (b := ρ.K * ρ.n)
        (Q := fun _ K T σ => Inside G i t c o old 0 K T σ ∧ Picked G K T c o p X)
        (.calm (.up (calls_sample _)) fun K T σ x r hr => ⟨x.1.calm (.up (calls_sample _)) r hr,
          x.2.mono (leaves_of_path ((Calm.up (calls_sample _)).later K) r hr).2 (grows _ _ r hr)⟩)
        (fun u => (judge_shares E k p X u).bind (b := 0) (fun _ => .pure _ fun _ _ _ y => ⟨y.1.2.1, y.1.2.2.1⟩) fun _ => .pure _ _)
        fun u => (R p X u).bind (b' := 0) fun _ => .pure _ _) fun X => ?_
      exact ((Calm.up (calls_sample _)).toReads.bind fun u => (R p X u).bind (b' := 0) fun _ => .pure _ _).mono (by omega)
    · exact .pure _ fun _ _ _ y => ⟨y.1.2.1, y.1.2.2.1⟩
  · split_ifs
    · exact ((Calm.look (μ := inner) (.challenges c.ssid (cts p))).toReads.bind fun X : Dig => (Calm.up (calls_sample _)).toReads.bind fun u =>
        (R p X u).bind (b' := 0) fun _ => .pure _ _).mono (by omega)
    · exact .pure _ _
end Rime.BoundSessions.Share.Mk

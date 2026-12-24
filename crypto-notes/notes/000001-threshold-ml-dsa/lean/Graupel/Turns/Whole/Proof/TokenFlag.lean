import Graupel.Turns.Count.Proof.Guess
import Graupel.Turns.Whole.Proof.TokenLayer
/-! # Graupel with tokens: over the ideal lock the flag seldom goes up -/
noncomputable section
namespace Graupel.Proof.Sign.Tokens
open Classical Finset Function Common Common.Hop
open Graupel.Lock (Stage)
open Graupel.Turns (Token lockLength)
open scoped ENNReal
variable {C : Caps} {E : Two.Sign.Engine} {T : Type}

abbrev Stages := Name → Stage (Vec 5 Fq)
abbrev Masks := Name → Party → Key → Fine
/-- What the proof reads of the host below: its stages and its count of attempts, its masks, and the ideal lock. -/
structure Below (C : Caps) (h : (x : Sign.Call Top Batch) → T → PMF (Reply E x × T)) (view : T → Stages × ℕ) (mask : Masks)
    (close : T → Name → T) : Prop where
  hide : ∀ τ j sd t, h (.ora (hidden τ j sd)) t = .pure (mask τ j sd, t)
  ora : ∀ z t, ∀ r ∈ (h (.ora z) t).support, view r.2 = view t
  more : ∀ x t, ∀ r ∈ (h (.more x) t).support, view r.2 = view t
  moment : ∀ x t, ∀ r ∈ (h (.use (.moment x)) t).support, (r.1 = none ∧ view r.2 = view t) ∨
    r.1 ≠ none ∧ (view t).2 < C.tries ∧ (view r.2).2 = (view t).2 + 1 ∧ ∀ a, a ≠ x.τ → (view r.2).1 a = (view t).1 a
  idle : ∀ (x : Close) t, (∀ n a z, (view t).1 x.τ ≠ .ready n a z) → h (.use (.lock x)) t = .pure (none, t)
  lock : ∀ (x : Close) t n a z F, (view t).1 x.τ = .ready n a z → mean (h (.use (.lock x)) t) F = mean (unif Key) fun sd =>
    mean (if Released x (n, a, z) then placed C (x.ask sd) 0 else unif _) fun y =>
      F (some (y, raised z + mask x.τ x.j sd), close t x.τ)
  closed : ∀ t τ, view (close t τ) = (update (view t).1 τ .over, (view t).2)
/-- An entry, and whether its token is still unread. -/
abbrev Late := Option (Entry Spare) × Bool
def Entry.given (o : Entry Spare) (tk : Token #o.A) : Entry Spare := { o with tk := tk }
def Entry.anew (o : Entry Spare) (b : Bool) : PMF (Token #o.A) := if b then unif _ else .pure o.tk
/-- An unread token is drawn anew. -/
def Late.law : Late → PMF (Option (Entry Spare))
  | (none, _) => .pure none
  | (some o, b) => (o.anew b).map fun tk => some (o.given tk)
def drawn (l : ((Name → Late) × Bool) × T) : PMF ((Cells × Bool) × T) :=
  (Subgaussian.pi fun τ => (l.1.1 τ).law).map fun e => ((e, l.1.2), l.2)
/-- The layer can read z. -/
def Sound (mask : Masks) (τ : Name) (o : Entry Spare) : Prop := ∃ y ∈ o.y, Even8 (y.2 - mask τ o.j (decode y.1))
/-- The token was read, and a reply that passes may raise the flag. -/
def Risk (mask : Masks) (st : Stage (Vec 5 Fq)) (τ : Name) (c : Late) : Prop :=
  c.2 = false ∧ ∃ o ∈ c.1, ¬ o.tested ∧ ((∃ n a z, st = .ready n a z) ∨ ¬ Sound mask τ o)
def Lost (mask : Masks) (d : Name → Late) (up : Bool) (st : Stages) : Prop := up ∨ ∃ τ, Risk mask (st τ) τ (d τ)
def unread (d : Name → Late) : ℕ := {τ | (d τ).2}.ncard
def price : ℝ≥0∞ := 1 / 2 ^ 192 + 1 / 2 ^ 250
def rest (C : Caps) (d : Name → Late) (n : ℕ) : ℝ≥0∞ := (C.tries - n + unread d : ℕ) * price
def potential (C : Caps) (mask : Masks) (d : Name → Late) (up : Bool) (v : Stages × ℕ) : ℝ≥0∞ :=
  ind (Lost mask d up v.1) + rest C d v.2
variable {mask : Masks} {d : Name → Late} {τ : Name} {c : Late} {st st' : Stages} {n : ℕ}
theorem rest_opened (lt : n < C.tries) : rest C (update d τ c) (n + 1) ≤ rest C d n := by
  have : unread (update d τ c) ≤ unread d + 1 := by
    refine (Set.ncard_le_ncard (t := insert τ _) (fun k hk => ?_) (Set.toFinite _)).trans (Set.ncard_insert_le ..)
    exact or_iff_not_imp_left.2 fun e => by simpa only [Set.mem_ofPred_eq, update_of_ne e] using hk
  exact mul_le_mul_left (Nat.cast_le.2 (by omega)) _
theorem rest_kept (k : c.2 → (d τ).2) : rest C (update d τ c) n ≤ rest C d n := by
  refine mul_le_mul_left (Nat.cast_le.2 (Nat.add_le_add_left (Set.ncard_le_ncard (fun a ha => ?_) (Set.toFinite _)) _)) _
  by_cases e : a = τ
  · subst e; exact k (by simpa using ha)
  · simpa only [Set.mem_ofPred_eq, update_of_ne e] using ha
theorem rest_read (k : (d τ).2) (k' : c.2 = false) : price + rest C (update d τ c) n ≤ rest C d n := by
  have : unread (update d τ c) < unread d := by
    refine Set.ncard_lt_ncard ⟨fun a ha => ?_, fun a => ?_⟩ (Set.toFinite _)
    · by_cases e : a = τ
      · exact e ▸ k
      · simpa only [Set.mem_ofPred_eq, update_of_ne e] using ha
    · simpa [k'] using a (show τ ∈ _ from k)
  rw [rest, ← one_add_mul]
  exact mul_le_mul_left (by exact_mod_cast by omega) _
theorem potential_le (safe : ¬ Lost mask d false st) (same : ∀ k, k ≠ τ → st' k = st k) {P : Prop} (risk : Risk mask (st' τ) τ c → P) :
    potential C mask (update d τ c) false (st', n) ≤ ind P + rest C (update d τ c) n := by
  refine add_le_add (ind_mono ?_) le_rfl
  rintro (h | ⟨k, h⟩)
  · cases h
  by_cases e : k = τ
  · subst e; exact risk (by simpa using h)
  · exact (safe (.inr ⟨k, by simpa only [update_of_ne e, same k e] using h⟩)).elim
theorem potential_safe (safe : ¬ Lost mask d false st) (same : ∀ k, k ≠ τ → st' k = st k) (risk : ¬ Risk mask (st' τ) τ c) :
    potential C mask (update d τ c) false (st', n) ≤ rest C (update d τ c) n :=
  (potential_le safe same risk).trans_eq (by rw [ind_false, zero_add])
variable {h : (x : Sign.Call Top Batch) → T → PMF (Reply E x × T)} {view : T → Stages × ℕ} {close : T → Name → T}
attribute [local irreducible] Subgaussian.pi each placed in
theorem flag_step (b : Below C h view mask close) (x : Call) (l : ((Name → Late) × Bool) × T) (F) (one : ∀ r, F r ≤ 1)
    (next : ∀ r l', mean (drawn l') (fun s => F (r, s)) ≤ potential C mask l'.1.1 l'.1.2 (view l'.2)) :
    mean (drawn l) (fun s => mean (above h x s) F) ≤ potential C mask l.1.1 l.1.2 (view l.2) := by
  obtain ⟨⟨d, up⟩, t⟩ := l
  by_cases safe : Lost mask d up (view t).1
  · exact (mean_le_one _ fun _ => mean_le_one _ one).trans ((ind_pos safe).ge.trans le_self_add)
  obtain rfl : up = false := by simpa using fun u => safe (.inl u)
  let P := Subgaussian.pi fun τ => (d τ).law
  have here (τ) (c : Late) (r up t') : mean c.law (fun a => mean P fun e => F (r, (update e τ a, up), t')) ≤
      potential C mask (update d τ c) up (view t') := by
    refine le_trans (le_of_eq ?_) (next r ((update d τ c, up), t'))
    rw [drawn, mean_map, show (fun k => (update d τ c k).law) = update (fun k => (d k).law) τ c.law from comp_update Late.law d τ c,
      Tool.mean_pi_update]
  have some' (τ) (o : Entry Spare) (u r t') : mean (o.anew u) (fun tk => mean P fun e =>
      F (r, (update e τ (some (o.given tk)), false), t')) ≤ potential C mask (update d τ (some o, u)) false (view t') := by
    have := here τ (some o, u) r false t'
    rwa [Late.law, mean_map] at this
  have read (τ) (o : Entry Spare) (r t') : mean P (fun e => F (r, (update e τ (some o), false), t')) ≤
      potential C mask (update d τ (some o, false)) false (view t') :=
    (mean_pure o.tk fun tk => mean P fun e => F (r, (update e τ (some (o.given tk)), false), t')).ge.trans (some' τ o false r t')
  have same (r t') (e : view t' = view t) : mean P (fun e => F (r, (e, false), t')) ≤ potential C mask d false (view t) := by
    have := next r ((d, false), t')
    rw [drawn, mean_map] at this
    exact e ▸ this
  have split (τ) (G : Cells → ℝ≥0∞) : mean P G = mean (d τ).law fun a => mean P fun e => G (update e τ a) := by
    rw [← Tool.mean_pi_update, update_eq_self]
  have idle (τ r) (k : ∀ a ∈ (d τ).law.support, ∀ e, mean (above h x ((update e τ a, false), t)) F =
      F (r, (update e τ a, false), t)) : mean P (fun e => mean (above h x ((e, false), t)) F) ≤ potential C mask d false (view t) := by
    refine le_trans (le_of_eq ?_) (same r t rfl)
    rw [split τ, split τ fun e => F (r, (e, false), t)]
    exact mean_congr _ fun a ha => congrArg _ (funext (k a ha))
  have cell {τ a} (ha : a ∈ (d τ).law.support) : ∀ o' ∈ a, ∃ o ∈ (d τ).1, ∃ tk, o' = o.given tk := by
    rcases k : d τ with ⟨_ | o, u⟩ <;> rw [k] at ha
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 ha; nofun
    · obtain ⟨tk, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
      rintro _ ⟨⟩; exact ⟨o, rfl, tk, rfl⟩
  rw [drawn, mean_map]
  rcases x with z | x | ⟨x, A, j⟩ | x | ⟨τ, w⟩
  · refine (congrArg _ (funext fun e => above_ora h e false t z F)).trans_le ?_
    exact (mean_comm ..).trans_le (mean_le _ fun r hr => same _ _ (b.ora z t r hr))
  · refine (congrArg _ (funext fun e => above_more h e false t x F)).trans_le ?_
    exact (mean_comm ..).trans_le (mean_le _ fun r hr => same _ _ (b.more x t r hr))
  · refine (congrArg _ (funext fun e => above_moment h e false t x A j F)).trans_le ?_
    refine (mean_comm ..).trans_le (mean_le _ fun ⟨r, t'⟩ hr => ?_)
    rcases b.moment x t _ hr with ⟨rfl, e⟩ | ⟨ne, lt, e, e'⟩
    · exact same _ _ e
    obtain ⟨w, rfl⟩ := Option.ne_none_iff_exists'.1 ne
    refine (mean_comm ..).trans_le ((some' x.τ ⟨A, j, 0, false, none⟩ true (some w) t').trans ?_)
    refine (potential_safe safe e' fun k => by cases k.1).trans (le_add_left ?_)
    exact (show (view t').2 = _ from e) ▸ rest_opened lt
  · by_cases c : ∀ o ∈ (d x.τ).1, ¬ lockLength #o.A ≤ 10380
    · refine idle x.τ none fun a ha e => above_unlocked _ _ _ (fun o' k => ?_) _
      obtain ⟨o, k', tk, rfl⟩ := cell ha o' (by rwa [update_self] at k)
      exact c o k'
    simp only [not_forall, not_not] at c
    obtain ⟨o, a, c⟩ := c
    obtain ⟨u, k⟩ : ∃ u, d x.τ = (some o, u) := ⟨_, Prod.ext a rfl⟩
    by_cases r : ∀ n a z, (view t).1 x.τ ≠ .ready n a z
    · refine idle x.τ none fun a ha e => ?_
      obtain ⟨tk, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 (k ▸ ha :)
      rw [above_lock (o := o.given tk) _ _ _ (update_self ..) c, b.idle ((o.given tk).close x c) t r]
      exact mean_pure ..
    simp only [not_forall, not_not] at r
    obtain ⟨n, p, z, r⟩ := r
    have done (e : u = false) : o.tested := by_contra fun i => safe (.inr ⟨x.τ, k ▸ ⟨e, o, rfl, i, .inl ⟨n, p, z, r⟩⟩⟩)
    have other (k) (e : k ≠ x.τ) : (view (close t x.τ)).1 k = (view t).1 k := by rw [b.closed]; exact update_of_ne e ..
    have count : (view (close t x.τ)).2 = (view t).2 := by rw [b.closed]
    let Φ (sd : Key) (y : Fin (lockLength #o.A + 3840) → Lock.Symbol) (tk : Token #o.A) := mean P fun e =>
      F (some (shown (lockLength #o.A) y), (update e x.τ (some (Entry.given
        (o.put (some (further (lockLength #o.A) y, raised z + mask x.τ o.j sd))) tk)), false), close t x.τ)
    have all : mean P (fun e => mean (above h (.lock x) ((e, false), t)) F) = mean (o.anew u) fun tk => mean (unif Key) fun sd =>
        mean (if Released (o.close x c) (n, p, z) then placed C (((o.given tk).close x c).ask sd) 0 else unif _) fun y => Φ sd y tk := by
      rw [split x.τ, k, Late.law, mean_map]
      refine congrArg _ (funext fun tk => Eq.trans (congrArg _ (funext fun e => ?_))
        ((mean_comm ..).trans (congrArg _ (funext fun sd => mean_comm ..))))
      rw [above_lock (o := o.given tk) _ _ _ (update_self ..) c, b.lock ((o.given tk).close x c) t n p z _ r]
      simp only [Option.elim, update_idem]; rfl
    refine all.trans_le (le_add_left ?_)
    by_cases rel : Released (o.close x c) (n, p, z)
    · simp only [if_pos rel]
      refine mean_le _ fun tk _ => mean_le _ fun sd _ => ?_
      refine (mean_mono _ (g' := fun y => ind (¬ o.tested ∧ decode (further (lockLength #o.A) y) ≠ sd) +
        rest C (update d x.τ (none, false)) (view t).2) fun y _ => ?_).trans ?_
      · refine (read ..).trans ((potential_le safe other ?_).trans (add_le_add le_rfl ?_))
        · rintro ⟨-, _, ⟨⟩, i, ⟨_, _, _, v⟩ | v⟩
          · simp [b.closed] at v
          · refine ⟨i, fun e => v ⟨_, rfl, ?_⟩⟩
            show Even8 (raised z + mask x.τ o.j sd - mask x.τ o.j (decode (further (lockLength #o.A) y)))
            rw [e, add_sub_cancel_right]; exact even_raised z
        · rw [count, ← update_idem (a := x.τ) (none, false)]
          exact rest_kept nofun
      refine (mean_add_const ..).trans_le ?_
      cases u
      · refine (add_le_add (mean_le _ fun _ _ => (ind_neg fun i => i.1 (done rfl)).le) le_rfl).trans ?_
        rw [zero_add]; exact rest_kept nofun
      · refine le_trans (add_le_add ?_ le_rfl) (rest_read (by rw [k]) rfl)
        exact (mean_ind_mono _ fun _ _ i => i.2).trans ((missed C (o.given tk) x c sd).trans le_add_self)
    · simp only [if_neg rel]
      refine (mean_comm ..).trans_le (mean_le _ fun sd _ => (mean_comm (o.anew u)
        (unif (Fin (lockLength #o.A + 3840) → Lock.Symbol)) fun tk y => Φ sd y tk).trans_le (mean_le _ fun y _ => ?_))
      refine (some' x.τ (o.put (some (further (lockLength #o.A) y, raised z + mask x.τ o.j sd))) u _ _).trans
        ((potential_safe safe other ?_).trans ?_)
      · rintro ⟨e, _, ⟨⟩, i, -⟩
        exact i (done e)
      · rw [count]; exact rest_kept (by rw [k]; exact id)
  · by_cases c : ∀ o ∈ (d τ).1, o.tested
    · refine idle τ none fun a ha e => above_untested _ _ _ (fun o' k => ?_) _
      obtain ⟨o, k', tk, rfl⟩ := cell ha o' (by rwa [update_self] at k)
      exact c o k'
    simp only [not_forall] at c
    obtain ⟨o, a, c⟩ := c
    obtain ⟨u, k⟩ : ∃ u, d τ = (some o, u) := ⟨_, Prod.ext a rfl⟩
    have quiet (r tk) : mean P (fun e => F (r, (update e τ (some (o.given tk).done), false), t)) ≤
        rest C (update d τ (none, false)) (view t).2 := by
      refine (read ..).trans ((potential_safe safe (fun _ _ => rfl) ?_).trans ?_)
      · rintro ⟨-, _, ⟨⟩, i, -⟩
        exact i rfl
      · rw [← update_idem (a := τ) (none, false)]; exact rest_kept nofun
    have fails (tk) (p : ¬ (o.given tk).Passes w) : mean P (fun e => mean (above h (.test τ w)
        ((update e τ (some (o.given tk)), false), t)) F) ≤ rest C (update d τ (none, false)) (view t).2 := by
      refine le_trans (le_of_eq (congrArg _ (funext fun e => ?_))) (quiet (some none) tk)
      rw [above_fails (o := o.given tk) _ _ _ (update_self ..) c p, update_idem]
    rw [split τ, k, Late.law, mean_map]
    refine le_add_left ?_
    cases u
    · refine (mean_pure ..).trans_le (le_trans ?_ (rest_kept (τ := τ) (c := (none, false)) nofun))
      by_cases p : (o.given o.tk).Passes w
      swap; · exact fails _ p
      obtain ⟨y, s, v⟩ : Sound mask τ o := by_contra fun i => safe (.inr ⟨τ, k ▸ ⟨rfl, o, rfl, c, .inr i⟩⟩)
      refine le_trans (le_of_eq (congrArg _ (funext fun e => ?_)))
        (quiet (some (some fun i => (((y.2 - mask τ o.j (decode y.1)) i).val / 2 ^ 8 : ℕ))) o.tk)
      rw [above_spare (o := o.given o.tk) _ _ _ (update_self ..) c p s, b.hide, update_idem]
      exact (mean_pure ..).trans (if_pos v)
    · refine (mean_mono _ (g' := fun tk => ind ((o.given tk).Passes w) + rest C (update d τ (none, false)) (view t).2)
        fun tk _ => ?_).trans ?_
      · by_cases p : (o.given tk).Passes w
        · exact (mean_le_one _ fun _ => mean_le_one _ one).trans ((ind_pos p).ge.trans le_self_add)
        · exact le_add_left (fails tk p)
      rw [mean_add_const]
      refine le_trans (add_le_add ?_ le_rfl) (rest_read (by rw [k]) rfl)
      exact ((mean_ind ..).trans_le (Turns.guarded_holds _ fun i => w i)).trans le_self_add
/-- The flag is up at the end with chance C.tries times the price at most. -/
theorem flag_rare {α : Type} (b : Below C h view mask close) (p : Prog Call (Call.Reply E) α) {t : T} (start : view t = (fun _ => .new, 0)) :
    val (above h) (fun _ u => indB u.1.2) p ((fun _ => none, false), t) ≤ C.tries * price := by
  have := Tool.val_le_mixed (h := above h) (fin := fun (_ : α) u => indB u.1.2) drawn
    (fun l => potential C mask l.1.1 l.1.2 (view l.2)) (fun _ u => by cases u.1.2 <;> simp [indB]) (fun _ l => ?_) (flag_step b) p
    ((fun _ => (none, false), false), t)
  · rw [drawn, mean_map, show (fun τ : Name => Late.law (none, false)) = fun τ => .pure ((fun _ => none : Cells) τ) from rfl,
      Subgaussian.pi_pure, mean_pure] at this
    refine this.trans_eq ?_
    have : ¬ Lost mask (fun _ => (none, false)) false (view t).1 := by rintro (h | ⟨_, _, _, h, _⟩) <;> cases h
    rw [potential, ind_neg this]
    simp [rest, unread, start]
  · rw [drawn, mean_map]
    refine (mean_const _ (indB l.1.2)).trans_le (le_add_right ?_)
    cases e : l.1.2
    · exact zero_le
    · exact (ind_pos (.inl rfl)).ge
end Graupel.Proof.Sign.Tokens

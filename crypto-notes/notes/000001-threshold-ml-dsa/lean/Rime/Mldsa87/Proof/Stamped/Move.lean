import Rime.Mldsa87.Proof.Stamped.HideLaw
import Rime.Mldsa87.Proof.Stamped.HideRun
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Share
open Classical Function Shared.Games Common
open scoped ENNReal
namespace Veil
variable {ρ : Row} {W : World ρ.n}
def ahead : Sim ρ W (Low.Ans (ρ := ρ) (W := W)) := { late with
  close := fun _ n => do let cm ← call (Low.tok n); (0, cm, ·) <$> call (Low.dig n) }
def behind : Sim ρ W (Low.Ans (ρ := ρ) (W := W)) := { moved false with
  shown := fun _ a _ => do let sd ← sample (unif Seed); (sd, ·) <$> call (Low.dig a.n) }
section
variable {σ σ' : Type} {h : Host (Low.Ans (ρ := ρ) (W := W)) σ} {h' : Host (Low.Ans (ρ := ρ) (W := W)) σ'} {I : σ → σ' → Prop} {t t'}
theorem Le.reads (l : ∀ x, Le h h' (call (.s x)) t (call (.s x)) t' fun a v a' v' => a' = a ∧ I v v') (i : I t t') (b x) :
    Le h h' (Share.reads call false false b x) t (Share.reads call false false b x) t' fun a v a' v' => a' = a ∧ I v v' := by
  cases x with
  | commit gid j sd =>
    simp only [Share.reads]
    cases b.cells ((gid, j), sd) with
    | some v => exact .pure ⟨rfl, i⟩
    | none => exact (l _).bind fun _ _ _ _ j => .pure j
  | stamp gid q cms total pads =>
    simp only [Share.reads]
    cases b.stamps _ with
    | some v => exact .pure ⟨rfl, i⟩
    | none => exact l _
  | _ => exact l _
theorem Le.inner (l : ∀ z u u', isMk z → I u u' → Le h h' (call z) u (call z) u' fun a v a' v' => a' = a ∧ I v v') (j : I t t')
    (i q a lab v K) : Le h h' (Share.inner i q a lab v K) t (Share.inner i q a lab v K) t' fun r u r' u' => r' = r ∧ r.2 = K ∧ I u u' := by
  have := Le.over l _ (inner_calls i q a lab v K) (inner_leaves i q a lab v K) t t' j
  rwa [via_call] at this
theorem Le.refl {α : Type} (p : L ρ W α) (t : σ) : Le h h p t p t fun a u a' u' => a' = a ∧ u' = u :=
  fun _ _ le => avg_le_avg _ fun _ _ => le _ _ _ _ ⟨rfl, rfl⟩
end
abbrev host (ρ : Row) (W : World ρ.n) := lazyHost (Low.law (ρ := ρ) (W := W) false)
abbrev Drawn (ρ : Row) (W : World ρ.n) := Tab (Low.Ans (ρ := ρ) (W := W))
variable {T U : Drawn ρ W}
theorem law_host (z : Low ρ W) : lawWith (host ρ W) (call z) T = peek (Low.law false z) (T z) T fun v => update T z (some v) := by
  rw [law_call]; exact lazyT_call ..
theorem update_both {P : Low ρ W → Prop} (e : ∀ z, P z → U z = T z) (z : Low ρ W) (v : z.Ans) (y) (p : P y) :
    update U z (some v) y = update T z (some v) y := by
  by_cases c : y = z
  · subst c; rw [update_self, update_self]
  · rw [update_of_ne c, update_of_ne c, e y p]
def isTok : Low ρ W → Bool | .tok _ => true | _ => false
def isDig : Low ρ W → Bool | .dig _ => true | _ => false

def First : Tie ρ W (Drawn ρ W) (Drawn ρ W) := fun _ n S T U => (∀ z, ¬ isTok z ∧ ¬ isDig z → U z = T z) ∧
  (∀ j : Fin W.qC, n ≤ j → U (.tok j) = none ∧ U (.dig j) = none) ∧ ∀ w ∈ S, w.a' = w.a
theorem First.read {c n S} (i : First c n S T U) (z : Low ρ W) (hz : ¬ isTok z ∧ ¬ isDig z) :
    Le (host ρ W) (host ρ W) (call z) T (call z) U fun a T' a' U' => a' = a ∧ First c n S T' U' :=
  Le.peek (law_host z) (by rw [law_host, i.1 z hz]) (fun _ => ⟨rfl, i⟩) fun v _ => ⟨rfl, update_both i.1 z v, fun j l => by
    rw [update_of_ne (by rintro rfl; exact hz.1 rfl), update_of_ne (by rintro rfl; exact hz.2 rfl)]; exact i.2.1 j l, i.2.2⟩
theorem fits_first : Fits (host ρ W) (host ρ W) late ahead First where
  mono := fun _ _ _ _ _ _ _ i l s => ⟨i.1, fun j k => i.2.1 j (l.trans k), fun w hw => i.2.2 w (s hw)⟩
  read x b n S T U i := Le.reads (fun _ => i.2.read _ (by simp [isTok, isDig])) i.2 _ x
  f y b n S T U i := i.2.read _ (by simp [isTok, isDig])
  mask i q a lab v K n S T U j := Le.inner (I := First K.book.cells n S)
    (fun z _ _ hz i => i.read z (by cases z <;> simp_all [isMk, isTok, isDig])) j i q a lab v K
  plan := ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  close st c n S T U i hn := fun F F' le => by
    show avg ((unif (Dig × Dig)).bind fun v => PMF.pure ((0, v), T)) F ≤ avg (lawWith _ ((call (Low.tok n)).bind _) U) F'
    rw [lawWith_bind, law_host, (i.2.1 n le_rfl).1, avg_bind', avg_bind', peek, Option.elim, avg_map']
    refine (mean_unif_prod _).le.trans (avg_le_avg _ fun cm _ => ?_)
    rw [lawWith_map, law_host]
    dsimp only
    rw [update_of_ne (a := Low.dig n) (by simp), (i.2.1 n le_rfl).2, avg_map', peek, Option.elim, avg_map']
    refine avg_le_avg _ fun pad _ => (avg_pure ..).le.trans ?_
    have off (y) (h1 : y ≠ .tok n) (h2 : y ≠ .dig n) : update (update U (.tok n) (some cm)) (.dig n) (some pad) y = U y := by
      rw [update_of_ne h2, update_of_ne h1]
    refine le _ _ _ _ ⟨rfl, fun o q b => ⟨fun z hz => ?_, fun j l => ?_, ?_⟩⟩
    · exact (off _ (by rintro rfl; exact hz.1 rfl) (by rintro rfl; exact hz.2 rfl)).trans (i.1 z hz)
    · have := i.2.1 j (by omega)
      have ne : j ≠ n := by rintro rfl; omega
      exact ⟨(off _ (by simpa using ne) (by simp)).trans this.1, (off _ (by simp) (by simpa using ne)).trans this.2⟩
    · rintro w (rfl | hw)
      · rfl
      · exact i.2.2 w hw
  shown w b c n S T U i _ hw := by
    rw [i.2.2 w hw]
    exact (Le.sample _).map fun _ _ _ _ ⟨e, e1, e2⟩ => ⟨by rw [e], e1 ▸ e2 ▸ ⟨i.1, i.2.1, fun y hy => i.2.2 y hy.1⟩⟩

def fixHost {Z : Type} {V : Z → Type} (g : (z : Z) → V z) : Host V Unit := fun x _ => .pure (g x, ())
def Second (g : (z : Low ρ W) → z.Ans) : Tie ρ W Unit Unit := fun _ _ S _ _ => ∀ w ∈ S, w.a.pad = g (.dig w.a.n) ∧ w.a'.n = w.a.n
theorem law_fix (g : (z : Low ρ W) → z.Ans) (z : Low ρ W) {β : Type} (f : z.Ans → L ρ W β) :
    lawWith (fixHost g) (call z >>= f) () = lawWith (fixHost g) (f (g z)) () := PMF.pure_bind ..
theorem fits_second (g : (z : Low ρ W) → z.Ans) : Fits (fixHost g) (fixHost g) ahead behind (Second g) where
  mono := fun _ _ _ _ _ _ _ i _ s w hw => i w (s hw)
  read x b n S _ _ i := (Le.refl _ _).mono fun _ _ _ _ j => ⟨j.1, i.2⟩
  f y b n S _ _ i := (Le.refl _ _).mono fun _ _ _ _ j => ⟨j.1, i.2⟩
  mask i q a lab v K n S _ _ j := Le.inner (I := Second g K.book.cells n S)
    (fun z _ _ _ i => (Le.refl _ _).mono fun _ _ _ _ j => ⟨j.1, i⟩) j i q a lab v K
  plan := ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  close st c n S _ _ i _ := Le.congr (Le.pure (a := (0, g (.tok n), g (.dig n))) (a' := (0, g (.tok n), 0)) ⟨rfl, fun o q b => by
    rintro w (rfl | hw); exacts [⟨rfl, rfl⟩, i w hw]⟩) ((law_fix ..).trans (law_fix ..)) (law_fix ..)
  shown w b c n S _ _ i _ hw := Le.draw _ fun sd => Le.congr (Le.pure (a := (sd, w.a.pad)) (a' := (sd, w.a.pad))
    ⟨rfl, fun y hy => i y hy.1⟩) rfl ((law_fix ..).trans (by rw [(i w hw).1, (i w hw).2]; rfl))

def Third : Tie ρ W (Drawn ρ W) (Drawn ρ W) := fun _ n S U T => (∀ z, ¬ isDig z → U z = T z) ∧
  (∀ j : Fin W.qC, n ≤ j → U (.dig j) = none) ∧ ∀ w ∈ S, U (.dig w.a.n) = none
theorem Third.read {c n S} (i : Third c n S U T) (z : Low ρ W) (hz : ¬ isDig z) :
    Le (host ρ W) (host ρ W) (call z) U (call z) T fun a U' a' T' => a' = a ∧ Third c n S U' T' :=
  have ne (j) : Low.dig j ≠ z := by rintro rfl; exact hz rfl
  Le.peek (by rw [law_host, i.1 z hz]) (law_host z) (fun _ => ⟨rfl, i⟩) fun v _ => ⟨rfl, update_both i.1 z v,
    fun j l => (update_of_ne (ne j) ..).trans (i.2.1 j l), fun w hw => (update_of_ne (ne _) ..).trans (i.2.2 w hw)⟩
theorem fits_third : Fits (host ρ W) (host ρ W) behind (moved false) Third where
  mono := fun _ _ _ _ _ _ _ i l s => ⟨i.1, fun j k => i.2.1 j (l.trans k), fun w hw => i.2.2 w (s hw)⟩
  read x b n S U T i := Le.reads (fun _ => i.2.read _ (by simp [isDig])) i.2 _ x
  f y b n S U T i := i.2.read _ (by simp [isDig])
  mask i q a lab v K n S U T j := Le.inner (I := Third K.book.cells n S)
    (fun z _ _ hz i => i.read z (by cases z <;> simp_all [isMk, isDig])) j i q a lab v K
  plan := ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  close st c n S U T i _ := (i.read (.tok n) (by simp [isDig])).map fun cm U' _ T' ⟨e, j⟩ => ⟨e, fun o q b =>
    ⟨j.1, fun k l => j.2.1 k (by omega), by rintro w (rfl | hw); exacts [j.2.1 n le_rfl, j.2.2 w hw]⟩⟩
  shown w b c n S U T i hn hw := by
    refine Le.draw _ fun sd => Le.map (Le.peek (μ := unif Dig) (o := none) (by rw [law_host, i.2.2 w hw]; rfl) (law_sample _ T)
      (J := fun x U' x' T' => x' = x ∧ Third c n {v ∈ S | v.a.n ≠ w.a.n} U' T')
      (fun _ => ⟨rfl, i.1, i.2.1, fun y hy => i.2.2 y hy.1⟩) fun x _ => ⟨rfl, fun z hz => ?_, fun j l => ?_, fun y hy => ?_⟩)
      fun _ _ _ _ j => ⟨by rw [j.1], j.2⟩
    · exact (update_of_ne (by rintro rfl; exact hz rfl) ..).trans (i.1 z hz)
    · have := hn w hw
      exact (update_of_ne (by rintro ⟨⟩; omega) ..).trans (i.2.1 j l)
    · exact (update_of_ne (by simpa using hy.2) ..).trans (i.2.2 y hy.1)
theorem countable_low (z : Low ρ W) : Countable z.Ans := by
  rcases z with x | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  · cases x <;> infer_instance
  all_goals infer_instance
end Veil
open Rime.Mldsa87.Share.Veil in
theorem moves (T : Tools) : Moves := by
  intro ρ W C' B _
  rw [stored, stored, chance_lazy T, chance_lazy T]
  refine ENNReal.toReal_mono (avg_ne_top _ fun _ => Share.Veil.ind_le_one _) ?_
  have same {σ σ' : Type} (a : Bool) (_ : σ) (a' : Bool) (_ : σ') (e : a' = a) : indB a ≤ indB a' := by rw [e]
  have one := Fits.play C' fits_first (t := fun _ => none) (t' := fun _ => none)
    ⟨fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ h => h.elim⟩ false B (fun r => indB r.1) (fun r => indB r.1) same
  have three := Fits.play C' fits_third (t := fun _ => none) (t' := fun _ => none)
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ h => h.elim⟩ false B (fun r => indB r.1) (fun r => indB r.1) same
  refine one.trans (le_trans ?_ three)
  rw [law_lazy, law_lazy, ← avg_map' _ Prod.fst indB, ← avg_map' _ Prod.fst indB, ← lazy_eq_map, ← lazy_eq_map]
  have := countable_low (ρ := ρ) (W := W)
  refine averaged _ _ _ _ (Low.law false) _ _ indB indB fun g => ?_
  show avg _ indB ≤ avg _ indB
  rw [Quantum.fixed_eq_lawWith, Quantum.fixed_eq_lawWith, avg_map', avg_map']
  exact Fits.play C' (fits_second g) (fun _ h => h.elim) false B _ _ same
end Rime.Mldsa87.Share

import Rime.Estimates.Repair.Proof.KeyGeneration.ShellRunTwoRun
noncomputable section
set_option linter.unusedSimpArgs false
namespace Rime.Estimates.Repair.Still.Keygen.Shell.On
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {g : (z : Ora T ⊕ Cell G) → Below T z} {C' : PieceSet G} {ld : Party G} {β ι : Type}
  {s : Box' T} {R : Run G} {p : Description G} {i : Party G} {σs rss : Party G → Dig} {V₁ V₂ : Dig} {e₁ : Party G → FirstEntry}
  {mine : SecondEntry G × G.W.identity.Sig} {e : Party G → SecondEntry G × G.W.identity.Sig} {ms : Party G → ℕ} {c : Party G → Key} {rho : Key} {sid : Dig}
  {e' : Party G → SecondEntry G}
theorem wr_foldl {f : β → ι → W T β} (st : List ι → β × Box' T) (l pre : List ι)
    (h : ∀ q x r, pre ++ l = q ++ x :: r → wr g C' ld (f (st q).1 x) (st q).2 = some (st (q ++ [x]))) :
    wr g C' ld (l.foldlM f (st pre).1) (st pre).2 = some (st (pre ++ l)) := by
  induction l generalizing pre with
  | nil => simp
  | cons x l ih =>
    rw [List.foldlM_cons, wr_then (h pre x l rfl)]
    simpa using ih (pre ++ [x]) (by simpa using h)
def m3Of (g : (z : Ora T ⊕ Cell G) → Below T z) (σs rss : Party G → Dig) (V₂ : Dig) (rho : Key) (sid : Dig) (e : Party G → SecondEntry G)
    (a : Party G) : ThirdEntry G := thirdOf (reads g a) a (σs a) (rss a) V₂ rho sid e ((dealtBy a).map (pieceAt g a (rss a) sid))
def outsOf (g : (z : Ora T ⊕ Cell G) → Below T z) (σs rss : Party G → Dig) (V₂ : Dig) (e : Party G → SecondEntry G) (a : Party G) :
    List (Parcel G × Dig × Dig) := (above a).map fun j => outOf (reads g a) a (σs a) (rss a) V₂ j (e j).ek
def runPre (g : (z : Ora T ⊕ Cell G) → Below T z) (C' : PieceSet G) (σs rss : Party G → Dig) (V₂ : Dig) (rho : Key) (sid : Dig)
    (e : Party G → SecondEntry G) (R : Run G) (pre : List (Party G)) : Run G := { R with
  three := fun a => if a ∈ pre ∧ Honest a then some (m3Of g σs rss V₂ rho sid e a, (outsOf g σs rss V₂ e a).map (·.1)) else R.three a
  more := fun a => if a ∈ pre ∧ Honest a then (((dealtBy a).map (pieceAt g a (rss a) sid)).map (·.1),
      fun j => if Honest j then 0 else ((outsOf g σs rss V₂ e a)[(above a).idxOf j]?.map (·.2.2)).getD 0) else R.more a
  rest := fun a => if a ∈ pre ∧ Honest a then (fun j => if a < j then restAt g C' (rss a) a j else []) else R.rest a }
def boxPre (g : (z : Ora T ⊕ Cell G) → Below T z) (C' : PieceSet G) (ld : Party G) (ms : Party G → ℕ) (σs rss : Party G → Dig) (V₂ : Dig)
    (rho : Key) (sid : Dig) (e : Party G → SecondEntry G) (s : Box' T) (pre : List (Party G)) : Box' T := { s with
  sent := fun a => if a ∈ pre ∧ Honest a then (fun j => if j ∈ above a ∧ Honest j then some (keptAt g a (σs a) V₂ e j) else none)
    else s.sent a
  past := ((pre.reverse.filter fun a => decide (Honest a)).flatMap fun a => pastOf a ld (ms a)) ++ s.past
  piece := if ld ∈ pre then some (some (pieceAt g ld (rss ld) sid C')) else s.piece
  image := if ld ∈ pre then (m3Of g σs rss V₂ rho sid e ld).images.map (V₂, imsOf g C' ld ld (rss ld) sid rho, ·) else s.image }
theorem fold_run (h : ∀ a, Honest a → AtThird g C' ld s ms a σs rss V₁ c rho sid e') (hld : Honest ld)
    (hs : ∀ a j, s.sent a j = none) (ht : s.taken = []) (hp : s.piece = none ∧ s.image = none) (R₀ : Run G) (hm : R₀.ms = ms)
    (hE : ∀ a, Honest a → ∃ E, piecesOf (reads g a) a (rss a) sid = some E)
    (tr : eo g (triesOf C' (at' g (.pieceKey (at' g (.dealDraw (rss ld) (.seed C'))) sid C')).1 sid (List.finRange 64) []) =
      some (some (pieceAt g ld (rss ld) sid C'))) :
    wr g C' ld ((parties G).foldlM (fun R a => if Honest a then third C' ld a (R.ms a) V₂ e' sid (g (.inl (.a rho))) R else pure R) R₀) s =
    some (runPre g C' σs rss V₂ rho sid e' R₀ (parties G), boxPre g C' ld ms σs rss V₂ rho sid e' s (parties G)) := by
  let st (q : List (Party G)) : Run G × Box' T := (runPre g C' σs rss V₂ rho sid e' R₀ q, boxPre g C' ld ms σs rss V₂ rho sid e' s q)
  have e0 : st [] = (R₀, s) := by
    simp only [st, runPre, boxPre, List.not_mem_nil, false_and, if_false, List.reverse_nil, List.filter_nil, List.flatMap_nil,
      List.nil_append]
  have key := wr_foldl (g := g) (C' := C') (ld := ld)
    (f := fun R a => if Honest a then third C' ld a (R.ms a) V₂ e' sid (g (.inl (.a rho))) R else pure R) st (parties G) [] fun q x r sp => ?_
  · rw [e0] at key; simpa using key
  have nx : x ∉ q := fun k => by
    have := List.nodup_finRange G.n; rw [show List.finRange G.n = _ from sp] at this
    exact (List.nodup_append.1 this).2.2 x k x (by simp) rfl
  have ml (a : Party G) : a ∈ q ++ [x] ↔ a ∈ q ∨ a = x := by simp
  by_cases hx : Honest x
  · simp only [if_pos hx]
    obtain ⟨E, hE'⟩ := hE x hx
    obtain rfl := pieces_eq hE'
    have k := h x hx
    have hx' : AtThird g C' ld (st q).2 ms x σs rss V₁ c rho sid e' :=
      ⟨k.o, k.lead, k.self, k.sub, k.star, k.ha, k.inj, k.has, k.kem, k.ek, k.seen, fun l => by
        subst l; simp only [st, boxPre, if_neg nx]; exact hp⟩
    have run := third_run hx' (fun j => by simp only [st, boxPre, nx, false_and, if_false]; exact hs x j) ht (st q).1 V₂ hE'
      (fun l => by subst l; exact tr)
    rw [show (st q).1.ms = ms from hm, run]
    refine congrArg some (Prod.ext ?_ ?_)
    · simp only [st, runPre]
      congr 1 <;> funext a <;> by_cases ka : a = x <;> simp [ka, hx, nx, ml, update_of_ne, m3Of, outsOf]
    · simp only [st, boxPre]
      congr 1
      · simp [List.reverse_append, hx, List.append_assoc]
      · funext a; by_cases ka : a = x <;> simp [ka, hx, nx, ml, update_of_ne]
      · by_cases kl : x = ld
        · subst kl; simp [nx]
        · simp [kl, ml, Ne.symm kl]
      · by_cases kl : x = ld
        · subst kl; simp [nx, m3Of]
        · simp [kl, ml, Ne.symm kl]
  · simp only [if_neg hx]
    refine (wr_pure _ _).trans (congrArg some (Prod.ext ?_ ?_))
    · simp only [st, runPre]
      congr 1 <;> funext a <;> by_cases ka : a = x <;> simp [ka, hx, ml]
    · have nl : ld ≠ x := fun k => hx (k ▸ hld)
      simp only [st, boxPre]
      congr 1
      · simp [List.reverse_append, hx]
      · funext a; by_cases ka : a = x <;> simp [ka, hx, ml]
      · simp [ml, nl]
      · simp [ml, nl]
theorem two_first (h : AtTwo g C' ld s R p i σs rss V₁ e₁ mine e) (h2 : R.e₂ = none)
    (hE : ∀ a, Honest a → ∃ E, piecesOf (reads g a) a (rss a) (toss' g V₁ e).2 = some E)
    (tr : eo g (triesOf C' (at' g (.pieceKey (at' g (.dealDraw (rss ld) (.seed C'))) (toss' g V₁ e).2 C')).1 (toss' g V₁ e).2
      (List.finRange 64) []) = some (some (pieceAt g ld (rss ld) (toss' g V₁ e).2 C'))) :
    let V₂ := v₂' g V₁ e; let t := toss' g V₁ e; let e' := fun j => (e j).1
    let R' := runPre g C' σs rss V₂ t.1 t.2 e' { R with e₂ := some e' } (parties G)
    wr g C' ld (onRun C' ld p i (R.ms i) R (.two 0 0 V₁ e₁ mine) (.two e)) s =
      some ((.three (m3Of g σs rss V₂ t.1 t.2 e' i) ((outsOf g σs rss V₂ e' i).map (·.1))
          (((dealtBy i).map (pieceAt g i (rss i) t.2)).map (·.1)), some (.three 0 0 V₁ V₂ e₁ t.1 t.2 (R'.more i).2 (m3Of g σs rss V₂ t.1 t.2 e' i)), R'),
        boxPre g C' ld R.ms σs rss V₂ t.1 t.2 e' { s with seen := some (fun j => (e j).1.coin, t.1, t.2, g (.inl (.a t.1))) } (parties G)) := by
  intro V₂ t e' R'
  have hi := h.hi; have o := h.o
  obtain ⟨cs, hts, hcs⟩ := h.toss
  obtain ⟨f1, f2, f3, f4⟩ := h.first h2
  have hld : Honest ld := fun c => by
    have := List.find?_some h.lead; simp only [decide_eq_true_eq] at this; exact this (h.sub C' h.self ld (not_not.2 c))
  simp only [onRun]
  refine (wr_then (two_view h)).trans ((wr_then (wr_keep h.keep s)).trans ((wr_then (op_seen (c := fun j => (e j).1.coin) o hts h.pid
    h.star (fun j => ?_) h.seen)).trans ?_))
  · split_ifs with hj
    exacts [fun n => (hcs j hj n).symm, h.test.2.2.2 j]
  have at3 : ∀ a, Honest a → AtThird g C' ld { s with seen := some (fun j => (e j).1.coin, t.1, t.2, g (.inl (.a t.1))) } R.ms a σs rss V₁
      (fun j => (e j).1.coin) t.1 t.2 e' := fun a ha =>
    ⟨o, h.lead, h.self, h.sub, h.star, ha, h.inj, h.has, h.kem, h.ek, rfl, fun _ => ⟨f3, f4⟩⟩
  simp only [h2, Option.isSome_none, Bool.false_eq_true, if_false]
  refine (wr_then (fold_run at3 hld f1 f2 ⟨f3, f4⟩ { R with e₂ := some e' } rfl hE tr)).trans ?_
  simp only [R', runPre, parties, List.mem_finRange, true_and, if_pos hi]
  rfl
theorem two_later (h : AtTwo g C' ld s R p i σs rss V₁ e₁ mine e) (h2 : R.e₂ = some fun j => (e j).1) {x} (hx : R.three i = some x) :
    let t := toss' g V₁ e
    wr g C' ld (onRun C' ld p i (R.ms i) R (.two 0 0 V₁ e₁ mine) (.two e)) s =
      some ((.three x.1 x.2 (R.more i).1, some (.three 0 0 V₁ (v₂' g V₁ e) e₁ t.1 t.2 (R.more i).2 x.1), R),
        { s with seen := some (fun j => (e j).1.coin, t.1, t.2, g (.inl (.a t.1))) }) := by
  intro t
  have o := h.o
  obtain ⟨cs, hts, hcs⟩ := h.toss
  simp only [onRun]
  refine (wr_then (two_view h)).trans ((wr_then (wr_keep h.keep s)).trans ((wr_then (op_seen (c := fun j => (e j).1.coin) o hts h.pid
    h.star (fun j => ?_) h.seen)).trans ?_))
  · split_ifs with hj
    exacts [fun n => (hcs j hj n).symm, h.test.2.2.2 j]
  simp only [h2, Option.isSome_some, if_true, pure_bind, hx]
  rfl
end Rime.Estimates.Repair.Still.Keygen.Shell.On

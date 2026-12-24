import Sylvanite.Proof.Impl.Pw.LimitRaidPlays
import Sylvanite.Spec.Code.Pw.LimitBlindPlay
import Sylvanite.Proof.Impl.Pw.HardenPlays
import Sylvanite.Proof.Math.Passwords.LimitBlind
/-! The code game of LimitBlindPlay follows `oblivious` and `unveiled` behind `blindFront`. -/
open Aeneas Aeneas.Std sylvanite_pw

namespace Sylvanite.Impl.Pw.LimitBlind
open Sylvanite.Pw Sylvanite.Pw.Harden Sylvanite.Pw.Limit HardenPlay LimitPlay Sylvanite.Comp

variable {𝒪 : List Byte → Block} [Hashing 𝒪] {η K St SK T : Type} {I : host.Host η K St SK} (H : HostSpec I)
  {J : limit.Ledger T} (S : LedgerSpec J)

omit [Hashing 𝒪] in
theorem deaf_exec {β} {ans : ∀ q : Call K St SK, η → q.Ans × η} {P : β → Prop} {p : Hon K St SK β} (c : Deaf P p) (h b h')
    (e : exec ans p h = some (b, h')) : P b := by
  induction p generalizing h with
  | pure a => cases e; exact c
  | query q k ih => exact ih _ (c.2 _) _ e
  | sample => cases e

theorem set_same {α} {l : List (Option α)} {i a} (h : l[i]?.join = some a) : l.set i (some a) = l := by
  obtain ⟨x, e⟩ := List.getElem?_eq_some_iff.1 (Option.join_eq_some_iff.1 h)
  rw [← e, List.set_getElem_self]

variable (rate : quota.Rate) {zero : T} (hz : S.view zero = fun _ => 0) (u t₀ t₁ : ℕ) (b : Bool)

theorem back_guarded {s : HardenPlay.Back K St} {j job} (g : s.shop.jobs[j]?.join = some job) (resp l now L) :
    ∃ y, backStep I H.ans J rate u t₀ t₁ b (.finish j resp, l, now) (s, L) =
        (fun o => (o.1.1, o.1.2, Function.update L l o.2)) <$> y ∧
      Guarded S ⟨L l, rate, u64 now⟩ 0 y (fun e => (.error e, s)) (s.step I H.ans b (.finish j resp)) id (bad ·.1) := by
  have e := set_same g
  obtain ⟨p, pw, secret | ⟨record, stale⟩⟩ := job <;>
    simp only [backStep, LimitPlay.shopStep, HardenPlay.Back.step, HardenPlay.Shop.step, g, Functor.map_map]
  · have := enrolled_guarded H S ⟨L l, rate, u64 now⟩ p secret resp
    refine ⟨_, ?_, this.map (f := Sum.elim (fun x => (.error x.1, { s with
      shop.jobs := s.shop.jobs.set j (some ⟨x.2, pw, .inl secret⟩) })) _) (fun _ => by simp [e]) (fun _ => rfl)
      fun _ => (bad_map ..).symm⟩
    rw [Functor.map_map]
    congr 1; funext ⟨x, _⟩; rcases x with _ | _ | _ <;> dsimp only [Prod.map, Sum.elim] <;>
      rcases s.book.jobs[j]? with _ | ⟨_, _ | _⟩ <;> rfl
  · refine ⟨_, ?_, (verified_guarded H S ⟨L l, rate, u64 now⟩ p stale resp).map
      (f := Sum.elim (fun x => (.error x.1, { s with
      shop.jobs := s.shop.jobs.set j (some ⟨x.2, pw, .inr (record, stale)⟩) })) _) (fun _ => by simp [e]) (fun _ => rfl)
      fun r => by rcases r with (_|_|_|_|_|_|_|_) | _ <;> rfl⟩
    rw [Functor.map_map]
    congr 1; funext ⟨x, _⟩; rcases x with _ | _ | _ <;> dsimp only [Prod.map, Sum.elim] <;>
      rcases s.book.jobs[j]? with _ | ⟨_, _ | _⟩ <;> rfl

structure BlindOf (c : HardenPlay.Back K St × (Fin u → T)) (x : (Known × (Fin u → Limit.Ledger)) × Harden.Back K St) :
    Prop where
  back : BackOf c.1 x.2
  known : x.1.1 = x.2.known
  led : x.1.2 = fun l => S.view (c.2 l)

omit [Hashing 𝒪] in
theorem finish_known {ans : ∀ q : Call K St SK, η → q.Ans × η} (shape) {s : Harden.Back K St} {j job}
    (g : s.shop.jobs[j]?.join = some job) (resp h o h') (e : exec ans (s.step shape b (.finish j resp)) h = some (o, h')) :
    o.2.known = s.known.note (.finish j resp) o.1 := by
  obtain ⟨p, pw, secret | ⟨record, stale⟩⟩ := job <;>
    simp only [Harden.Back.step, Harden.Shop.step, g, Functor.map_map, exec_map] at e <;>
    obtain ⟨⟨r, _⟩, -, ⟨⟩⟩ := Option.map_eq_some_iff.1 e <;>
    rcases r with _ | _ <;> rcases x : s.jobs[j]? with _ | ⟨v, _ | _⟩ <;>
    simp [Harden.Back.known, Known.note, Shop.open, List.map_set, x, Except.map]

theorem blind_step {q s s'} (hq : (blind I H.ans J rate zero u t₀ t₁ b none).small q) (hs : BlindOf S u s s') :
    Agrees H.ans (fun a c => a.1 = c.1 ∧ BlindOf S u a.2 c.2) (backStep I H.ans J rate u t₀ t₁ b q s)
      (((Harden.oblivious H.shape b).through (blindFront (rateV rate) u t₀ t₁)).step q s') := by
  obtain ⟨q, l, now⟩ := q; obtain ⟨s, L⟩ := s; obtain ⟨⟨w, L'⟩, s'⟩ := s'
  obtain ⟨hq, hn⟩ := hq
  have ⟨back, known, led⟩ := hs
  dsimp only at back known led hn
  subst known led
  have F := back_agrees H b q hq back
  cases q <;> simp only [Game.through, blindFront]
  case finish j resp =>
    have ej : s'.shop.jobs[j]?.join = s.shop.jobs[j]?.join.map jobV := by
      rw [back.shop.eq]; simp only [HardenPlay.Shop.view, List.getElem?_map]
      rcases s.shop.jobs[j]? with _ | _ | _ <;> rfl
    have lv : s'.known.live.getD j false = s.shop.jobs[j]?.join.isSome := by
      rw [← Option.isSome_map (f := jobV), ← ej]
      simp only [Harden.Back.known, Shop.open, List.getD_eq_getElem?_getD, List.getElem?_map]
      rcases s'.shop.jobs[j]? with _ | _ | _ <;> rfl
    rw [lv]
    rcases g : s.shop.jobs[j]?.join with _ | job
    · simp only [backStep, LimitPlay.shopStep, g]
      exact .pure ⟨rfl, hs⟩
    obtain ⟨y, e, G⟩ := back_guarded H S rate u t₀ t₁ b g resp l now L
    rw [e]
    rcases hr : reserve (rateV rate) now (S.view (L l)) 0 with x | L₁
    · refine (G.refused F (by rwa [u64_val hn])).map (k := fun _ => _) ?_
      rintro ⟨_, t⟩ _ ⟨rfl, z⟩
      exact ⟨rfl, back, rfl, ((Function.comp_update S.view L l t).trans (by rw [show S.view t = _ from z]; exact Function.update_eq_self ..)).symm⟩
    · simp only [Option.isSome_some]
      erw [sim_map, sim_ask, Functor.map_map]
      refine (G.done (F.and (finish_known b _ (ej.trans (by rw [g]; rfl)) resp)) (by rwa [u64_val hn])).map ?_
      rintro ⟨_, t⟩ c ⟨a, rfl, ⟨⟨x, y⟩, w⟩, z⟩
      exact ⟨x, y, w.symm, ((Function.comp_update S.view L l t).trans (by rw [show S.view t = _ from z, x]; rfl)).symm⟩
  all_goals
    simp only [backStep]
    erw [sim_map, sim_ask, Functor.map_map (x := (Harden.oblivious H.shape b).step _ s')]
    refine (F.and (deaf_exec (back_calm _ b _ (by simp) s'))).map ?_
    rintro _ _ ⟨⟨x, y⟩, w⟩
    exact ⟨x, y, w.symm, rfl⟩

include hz
theorem oblivious_follows : Follows H.ans (blind I H.ans J rate zero u t₀ t₁ b none)
    ((Harden.oblivious H.shape b).through (blindFront (rateV rate) u t₀ t₁)) (BlindOf S u) where
  init := ((HardenPlay.oblivious_follows H b).init.and (P := fun s => s.known = {}) fun _ _ _ e => by
    cases e; rfl).map fun _ _ x => ⟨x.1, x.2.symm, by simp [hz, blindFront]⟩
  step _ _ _ hq hs := .det (blind_step (zero := zero) H S rate u t₀ t₁ b hq hs)
  tick _ _ _ h := h
  judge _ _ _ _ := rfl

theorem unveiled_follows {d : Final.Bytes} (hd : d.length = 32) : Follows H.ans (blind I H.ans J rate zero u t₀ t₁ b (some d))
    ((Harden.unveiled H.shape d b).through (blindFront (rateV rate) u t₀ t₁)) (BlindOf S u) where
  init := .pure ⟨⟨rfl, ⟨rfl, by simp, by simp, by simp⟩, hd, by simp, by simp, by simp⟩, rfl, by simp [hz, blindFront]⟩
  step _ _ _ hq hs := .det (blind_step (zero := zero) H S rate u t₀ t₁ b hq hs)
  tick _ _ _ h := h
  judge _ _ _ _ := rfl

end Sylvanite.Impl.Pw.LimitBlind

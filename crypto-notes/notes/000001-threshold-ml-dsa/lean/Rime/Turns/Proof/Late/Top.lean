import Rime.Turns.Proof.Late.Last
import Rime.Turns.Proof.Late.Light
/-! # Rime in turns: the layer late carries the quorum win -/
open Common Common.Hop
noncomputable section
namespace Rime.Turns
open Classical Finset Function Shared.Games Common
open scoped ENNReal
open Rime.Masked (setting Wraps Session Values)
variable {ρ : Row} {W : World ρ.n} {T : ℕ} {t : Lo ρ W} {ts : Si ρ W T} {form : Form} {C' : PieceSet (setting ρ W)} {α : Type}
def hostL (C' : PieceSet (setting ρ W)) (t : Lo ρ W) (ts : Si ρ W T) (x : Dealt.Call (Tq ρ W T form true)) (s : Ls ρ W T form) :
    PMF (x.Reply × Ls ρ W T form) :=
  (lawWith (semL t ts) (midHost form C' x s.1.1) (s.1.2, s.2)).map fun r => (r.1.1, (r.1.2, r.2.1), r.2.2)
abbrev lateHost (form : Form) (C' : PieceSet (setting ρ W)) := relay (T := T) (quorum := true) form C' lateGate (lateStep form)
def Dead (t : Lo ρ W) (ts : Si ρ W T) (s : Ls ρ W T form) : Prop := s.1.1.1.lost ∨ ¬ Clear t ts s.1.1.2
def Won (form : Form) (t : Lo ρ W) (u : Rs ρ W T) : Prop := form = .gates ∧ WonAt t u.1.1 u.1.2
theorem mid_setup (y : Setup ρ W) (s : Dealt.State (Tq ρ W T form true)) (pts) : midHost form C' (y.call _) (s, pts) =
    (fun r => (r.1, r.2, pts)) <$> (Dealt.answer C' (y.call _) s).via fun z => sample z.law := by cases y <;> rfl
theorem leaves_via {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} {p : Prog Q R α} (h : Leaves P p)
    (r : (x : Q) → Prog Q' R' (R x)) : Leaves P (p.via r) := by
  induction p with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact Share.leaves_any (r x) fun y => ih y (h y)
theorem lost_stays {Tn : Signer (setting ρ W)} (y : Setup ρ W) (s : Dealt.State Tn) (h : s.lost) :
    Leaves (·.2.lost) (Dealt.answer C' (y.call Tn) s) := by
  cases y with
  | tries => exact Share.leaves_ite (fun _ => leaves_map _ fun _ => h) fun _ => h
  | deal img => rw [answer_deal]; cases dealOut s.A s.star s.img <;> exact h
  | load i E k =>
    obtain ⟨rho, A, ks, star, im, sh, lost, gr, links, lg⟩ := s
    obtain ⟨o, -, e⟩ := answer_load (C' := C') i E k A star im sh
    rw [e]; rcases o with _ | _ | _; exacts [h, rfl, h]
  | name gid vs =>
    rw [answer_name]
    show Dealt.State.lost (s.img.elim s _)
    cases s.img with
    | none => exact h
    | some img => rw [Option.elim]; split_ifs <;> exact h
theorem dead_stays (x) (s : Ls ρ W T form) (d : Dead t ts s) : ∀ r ∈ (hostL C' t ts x s).support, Dead t ts r.2 := by
  obtain ⟨⟨⟨s, pts⟩, σ⟩, S⟩ := s
  intro r₀ h₀
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h₀
  clear h₀
  have key : Leaves (fun r => (s.lost → r.2.1.lost) ∧ pts ⊆ r.2.2) (midHost form C' x (s, pts)) := by
    have setup (y : Setup ρ W) : Leaves (fun r => (s.lost → r.2.1.lost) ∧ pts ⊆ r.2.2) (midHost form C' (y.call _) (s, pts)) := by
      rw [mid_setup]
      by_cases l : s.lost
      · exact leaves_bind (leaves_via (lost_stays y s l) _) fun _ e => ⟨fun _ => e, fun _ => id⟩
      · exact leaves_map _ fun _ => ⟨fun e => (l e).elim, fun _ => id⟩
    rcases x with (x | ⟨gid, mu⟩ | x) | y | _ | img | ⟨i, E, k⟩ | ⟨gid, vs⟩ | ⟨i, l, free, x⟩
    iterate 4 exact leaves_map _ fun _ => ⟨id, fun _ => id⟩
    exacts [setup .tries, setup (.deal img), setup (.load i E k), setup (.name gid vs), by
      rw [midHost]
      split
      · exact leaves_map _ fun _ => ⟨id, List.subset_append_right ..⟩
      · exact ⟨id, fun _ => id⟩]
  have := lawWith_leaves key _ r hr
  exact d.imp this.1 fun n c => n (c.mono this.2)
theorem below_stays {p : U ρ W T α} (c : Law.Calls msgs p 0) (u) : ∀ r ∈ (lawWith (semR C' t ts) p u).support, r.2.1 = u.1 := by
  induction p generalizing u with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]
  | draw l k ih => intro r hr; obtain ⟨b, hl, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (c b hl) u r hb
  | ask x k ih =>
    intro r hr
    obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    refine (ih y.1 (Law.calls_mono (c.2 _) (Nat.sub_le ..)) _ r hb).trans ?_
    rcases x with x | z
    · obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
      rcases x with _ | _ | _ | _ | _ | _ | _
      iterate 2 cases (PMF.mem_support_pure_iff _ _).1 hw; rfl
      all_goals exact absurd c.1 (by simp [Dealt.Call.isOra])
    · obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy; rfl
theorem won_stays (x) (u : Rs ρ W T) (w : Won form t u) : ∀ r ∈ (hostR C' t ts (lateHost form C') x u).support, Won form t r.2 := by
  obtain ⟨⟨a, d⟩, S⟩ := u
  intro r₀ h₀
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h₀
  clear h₀
  have read {x : Dealt.Call (Tq ρ W T form true)} {p : U ρ W T x.Reply} (e : lateHost form C' x a = (·, a) <$> p) (c : Law.Calls msgs p 0) {r}
      (hr : r ∈ (lawWith (semR C' t ts) (lateHost form C' x a) (d, S)).support) : Won form t ((r.1.2, r.2.1), r.2.2) := by
    rw [e] at hr
    obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
    have := below_stays c _ y hy
    exact this ▸ w
  have setup (y : Setup ρ W) {r} (hr : r ∈ (lawWith (semR C' t ts) (lateHost form C' (y.call _) a) (d, S)).support) :
      Won form t ((r.1.2, r.2.1), r.2.2) := by
    rw [y.right] at hr
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    have kp := y.kept z hz
    obtain ⟨f, p, g, k, u, salt, e, st, l, c, lost, all⟩ := w
    exact ⟨f, p, g, k, u, salt, (y.still z.1).2.2.2.2.2.trans e, kp.seat _ _ _ st, kp.links ▸ l, c, kp.safe all ▸ lost, fun i hi =>
      let ⟨v, q⟩ := Option.isSome_iff_exists.1 (all i hi); by rw [kp.shares i v q]; rfl⟩
  have P := prices_msg (ρ := ρ) (W := W) (T := T)
  rcases x with (x | ⟨gid, mu⟩ | x) | y | _ | img | ⟨i, E, k⟩ | ⟨gid, vs⟩ | ⟨i, l, free, x⟩
  · exact read rfl (P.ora _ rfl) hr
  · exact read rfl (P.side _ 0) hr
  · exact read rfl (calls_le (m := 0) (P.side _ 0) (fun _ => calls_ite (calls_shaded P ..) (P.side _ 0)) le_rfl) hr
  · exact read rfl (P.ora _ rfl) hr
  · exact setup .tries hr
  · exact setup (.deal img) hr
  · exact setup (.load i E k) hr
  · exact setup (.name gid vs) hr
  · obtain ⟨-, p, -, -, -, -, e, -⟩ := id w
    exact read (p := pure _) (relay_idle (.inr (.inr (by rw [show a.early = _ from e]; simp))) ..) trivial hr
theorem late_host (x) (s : Ls ρ W T form) (u) (r : lateRel t ts s u) (live : ¬ Dead t ts s) :
    Cpl (hostL C' t ts x s) (hostR C' t ts (lateHost form C') x u) fun y y' =>
      Dead t ts y.2 ∨ Won form t y'.2 ∨ (y'.1 = y.1 ∧ lateRel t ts y.2 y'.2) := by
  obtain ⟨⟨⟨s, pts⟩, σ⟩, S⟩ := s; obtain ⟨⟨a, d⟩, S'⟩ := u; obtain ⟨L, rfl, rfl, h, X⟩ := r
  dsimp only at h X
  have read {x : Dealt.Call (Tq ρ W T form true)} {p : M ρ W T x.Reply} {p' : U ρ W T x.Reply}
      (e : midHost form C' x (d.up form true L a.log, pts) = (·, d.up form true L a.log, pts) <$> p) (e' : lateHost form C' x a = (·, a) <$> p')
      (c : Cpl (lawWith (semL t ts) p (a.sent, S)) (lawWith (semR C' t ts) p' (d, S')) fun r y =>
        y.1 = r.1 ∧ r.2.1 = a.sent ∧ y.2.1 = d ∧ Extra t ts form pts r.2.2 a d y.2.2) :
      Cpl (hostL C' t ts x (((d.up form true L a.log, pts), a.sent), S)) (hostR C' t ts (lateHost form C') x ((a, d), S')) fun y y' =>
        Dead t ts y.2 ∨ Won form t y'.2 ∨ (y'.1 = y.1 ∧ lateRel t ts y.2 y'.2) := by
    rw [hostL, hostR, e, e', lawWith_map, lawWith_map, PMF.map_comp, PMF.map_comp]
    refine c.map fun ⟨_, _, _⟩ ⟨_, _, _⟩ ⟨e₁, e₂, e₃, e₄⟩ => ?_
    cases e₁; cases e₂; cases e₃
    exact .inr (.inr ⟨rfl, L, rfl, rfl, h, e₄⟩)
  have both {β : Type} {p : M ρ W T β} {p' : U ρ W T β} {v : β} (e : lawWith (semL t ts) p (a.sent, S) = .pure (v, a.sent, S))
      (e' : lawWith (semR C' t ts) p' (d, S') = .pure (v, d, S')) : Cpl (lawWith (semL t ts) p (a.sent, S)) (lawWith (semR C' t ts) p' (d, S'))
      fun r y => y.1 = r.1 ∧ r.2.1 = a.sent ∧ y.2.1 = d ∧ Extra t ts form pts r.2.2 a d y.2.2 := by
    rw [e, e']; exact Cpl.pure ⟨rfl, rfl, rfl, X⟩
  have setup (y : Setup ρ W) : Cpl (hostL C' t ts (y.call _) (((d.up form true L a.log, pts), a.sent), S))
      (hostR C' t ts (lateHost form C') (y.call _) ((a, d), S')) fun z y' =>
        Dead t ts z.2 ∨ Won form t y'.2 ∨ (y'.1 = z.1 ∧ lateRel t ts z.2 y'.2) := by
    rw [hostL, hostR, y.right, mid_setup, lawWith_map, law_quiet (fun z => z.law.support_nonempty.some) _ (y.quiet _), y.left (t := t)]
    simp only [PMF.map_comp]
    refine Cpl.maps _ fun r hr => .inr (.inr ?_)
    obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ := y.still (C' := C') (a := a) r.1
    have kp := y.kept r hr
    refine ⟨rfl, L, by simp only [comp, e₁], e₃.symm, h.setup y r hr, X.1.step (fun _ => id) (e₁ ▸ fun _ => id) (e₆.trans X.1.early)
      (e₃ ▸ fun _ => id) (e₃ ▸ fun _ => .inl) e₄ e₅ kp.group kp.seat (fun x _ => congrArg (fun f => (f x).other) kp.links) (fun x b q g hg => ?_)
      (fun _ _ _ _ z => .inl (kp.log ▸ z)) fun _ _ _ _ z => .inl (kp.log ▸ z), ?_⟩
    · replace q : (a.slots x).held = some b := e₂ ▸ q
      obtain ⟨-, g', _, _, st, -⟩ := (h.slot x).held b q
      cases (kp.group g' st.1).symm.trans hg
      exact X.1.held x b q _ st.1
    · show ∀ w ∈ (y.next C' r.1 a).waiting, ¬ SentAll ts (y.next C' r.1 a).sent _
      rw [e₃, e₄]; exact X.2
  rcases x with (x | ⟨gid, mu⟩ | x) | y | _ | img | ⟨i, E, k⟩ | ⟨gid, vs⟩ | ⟨i, l, free, x⟩
  · exact read rfl rfl (both (left_low _) (run_s _))
  · exact read rfl rfl (both (left_ask_ap ..) (run_ap ..))
  · refine read rfl rfl ?_
    rw [left_ask_gate, lateGate, law_then (run_ap ..)]
    by_cases c : x.needs ≠ ∅ ∧ Gates.Right a.sent x (ts (.ap x.gid x.mu))
    · rw [if_pos c, if_pos (by exact c)]; exact cpl_shaded X (SentAll.of_right (x := x) c.2)
    · rw [if_neg c, if_neg (by exact c), run_gate]; exact Cpl.pure ⟨rfl, rfl, rfl, X⟩
  · exact read rfl rfl (both (left_f _) (run_hash _))
  · exact setup .tries
  · exact setup (.deal img)
  · exact setup (.load i E k)
  · exact setup (.name gid vs)
  rcases hg : d.group with _ | g
  · exact read (p := pure _) (p' := pure _) (by rw [midHost, show (d.up form true L a.log).group = none from hg]; rfl)
      (relay_idle (.inl (h.group.trans hg)) ..) (both rfl rfl)
  rcases hs : d.shares i with _ | ⟨E, k⟩
  · exact read (p := pure _) (p' := pure _) (by rw [midHost, show (d.up form true L a.log).group = _ from hg,
      show (d.up form true L a.log).shares i = none from hs]; rfl) (relay_idle (.inr (.inl (by rw [h.keys, hs]; rfl))) ..) (both rfl rfl)
  rw [hostL, midHost, show (d.up form true L a.log).group = _ from hg, show (d.up form true L a.log).shares i = _ from hs, hostR,
    lateHost, relay_request (h.group.trans hg) (by rw [h.keys, hs]; rfl) X.1.early, lawWith_map, PMF.map_comp]
  dsimp only
  rw [lawWith_map, PMF.map_comp]
  refine (late_step (C' := C') (l := l) h X hg hs (fun e => live (.inl e)) free x).map fun r y j => ?_
  rcases j with j | j | ⟨e, e', B, st, X'⟩
  · exact .inl (.inr j)
  · exact .inr (.inl j)
  obtain ⟨⟨y₁, a'⟩, d', S₁⟩ := y
  cases e
  exact .inr (.inr ⟨rfl, _, Eq.trans (by simp only [comp, DS.up, hg]; rfl) (st.up _ _).symm, e', B, X'⟩)

def placeL : Both ρ W T → Both ρ W T ⊕ Gate ρ W T
  | .inr (.shade x) => .inr x | .inl z => .inl (.inl z) | .inr (.ap gid mu) => .inl (.inr (.ap gid mu))
  | .inr (.gate x) => .inl (.inr (.gate x)) | .inr (.key p i ap) => .inl (.inr (.key p i ap))
def backL : (z : Both ρ W T) → Two Both.Ans (fun _ => Seed) (placeL z) → z.Ans
  | .inr (.shade _), v | .inl _, v | .inr (.ap ..), v | .inr (.gate _), v | .inr (.key ..), v => v
def backR : (z : Side ρ W T ⊕ Low ρ W) → Two Both.Ans (fun _ => Seed) (placeL z.swap) → Two Side.Ans Dealt.Ora.Ans z
  | .inl (.shade _), v | .inr _, v | .inl (.ap ..), v | .inl (.gate _), v | .inl (.key ..), v => v
theorem placeL_injective : Injective (placeL (ρ := ρ) (W := W) (T := T)) := by
  rintro (_ | (_ | _ | _ | _)) (_ | (_ | _ | _ | _)) e <;> simp_all [placeL]
theorem delayed : Delayed := fun ρ W T form C' _ few B => by
  have e : (if form = .gates then wholeGame C' else dealtGame (Masked.signer ρ W) .released C') =
      Game.on Dealt.Ora.law (begin _) (Dealt.answer C') (lastR form) := by cases form <;> rfl
  rw [e, show late form C' = layerOf (lateHost form C') lateOut from rfl, chance_right, joined, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  let ν := laws (laws (Dealt.Ora.law (T := Masked.signer ρ W)) (Side.law (ρ := ρ) (W := W) (T := T))) fun _ : Gate ρ W T => unif Seed
  rw [← tables.1 _ _ _ Both.Ans _ (laws Dealt.Ora.law Side.law) ν placeL backL _ placeL_injective fun z => by
      rcases z with _ | (_ | _ | _ | _) <;> exact PMF.map_id _,
    ← tables.1 _ _ _ _ _ (laws Side.law Dealt.Ora.law) ν (fun z => placeL z.swap) backR _
      (placeL_injective.comp Sum.swap_leftInverse.injective) fun z => by rcases z with (_ | _ | _ | _) | _ <;> exact PMF.map_id _]
  have (j : Both ρ W T) : Countable j.Ans := by rcases j with z | z <;> exact inferInstanceAs (Countable z.Ans)
  refine half_le _ fun tj => ?_
  let t : Lo ρ W := fun z => tj (.inl z)
  let ts : Si ρ W T := fun z => tj (.inr z)
  have eR : (fun z S => lawWith (half tj) (backR z <$> call (placeL z.swap)) S) = semZ t ts := by
    funext z S
    rw [lawWith_map, lawWith_call]
    rcases z with (_ | _ | _ | _) | _ <;> first | exact PMF.pure_map .. | exact PMF.map_id _
  have eL : (fun z S => lawWith (half tj) (backL z <$> call (placeL z)) S) = semB t ts := by
    funext z S
    rw [lawWith_map, lawWith_call]
    rcases z with _ | (_ | _ | _ | _) <;> first | exact PMF.pure_map .. | exact PMF.map_id _
  have eH : Common.under (semB t ts) (Law.nest (midHost form C') (Hop.under Dealt.Ora.Ans Gates.idealHost)) = hostL C' t ts := by
    funext x s
    rw [Common.under, Law.nest, lawWith_map, lawWith_serve, PMF.map_comp, PMF.map_comp, hostL]
    congr 2; funext y u
    rcases y with c | z
    · rw [Hop.under, second, lawWith_via]
      exact congrArg (fun h => PMF.map _ (lawWith h _ _)) (funext₂ fun _ _ => lawWith_call ..)
    · exact (congrArg _ (PMF.pure_bind ..)).trans (PMF.pure_map ..)
  rw [lawWith_via, lawWith_via, eR, eL, avg_right, avg_play, eH]
  refine le_of_eq_of_le ((Share.avg_bind' ..).trans (congrArg _ (funext fun rho => (Share.avg_bind' ..).trans (congrArg _ (funext fun A =>
    (Share.avg_bind' ..).trans (congrArg _ (funext fun ks => avg_pure ..))))))) (opening_le fun rho A ks => ?_)
  refine val_le_won (fin := finL t ts) (lateRel t ts) (Dead t ts) (Won form t) (fun _ _ => Share.avg_le fun _ => Share.ind_le_one _)
    (fun o s d => le_antisymm (finL_le fun l c => (d.elim l (· c)).elim) zero_le) dead_stays won_last won_stays (late_last few)
    (fun x s u F F' r live le => late_host x s u r live F F' fun y y' => le _ _ _ _) _ _ _
    ⟨_, rfl, rfl, base_first t ts rho A ks, ⟨rfl, ?_, ?_, ?_, fun _ => .inr (.inr ⟨rfl, rfl, ?_⟩), ?_, ?_⟩, ?_⟩
  all_goals simp [Above.start, DS.first]
end Rime.Turns

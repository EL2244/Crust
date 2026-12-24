import Graupel.Adaptive.Keygen.Proof.RoundsBack.Carries.Steps
/-! # The pads carry the move: a message on the two tables, and what comes before it -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsBack.Carry
open Classical Finset Function Common Common.Threshold
open Common.Channels (Only)
open Graupel.Keygen.Whole (Padded Public Stream View)
open Graupel.Keygen.Whole.Order (Grows take_range)
open Graupel.Keygen.Links (Tools Peer Steps Seat Order Message Ring prim signed Views)
open Wire (Vault Store note reading)
open Wire.Laying (keeper cells)
open Back.Gather (Low low known takes_of_mem)
open Back.Gather.Carry (bind_one of_coupled)
variable {Λ : Tools} {T N : ℕ} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {U : Back.Under T N F} {P : Public} {α β : Type}
  {o : Padded} {e : Wire.Spare} {C : Finset Party} {l l' : Party} {G : Spot Λ → Padded} {S : Spot Λ → Prop} {a b : Sheet Λ U}

/-! ## The two calls that read pads -/
theorem via_bind' {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (k : (x : Q) → Prog Q' R' (R x)) (p : Prog Q R α) (f : α → Prog Q R β) :
    (p >>= f).via k = p.via k >>= fun a => (f a).via k := via_bind ..
theorem real_pad (w : Vault Λ) (i ι d x) : (w.real N (relay T N F P) C (.inr (.pad i ι d x)) : Lower Λ T N F _) =
    (fun z => (x + z, w)) <$> zero T N F w.store i ι d := by
  rw [real_eq, keeper, Ring.answer, via_map, Wire.caller, zero_eq, Functor.map_map, Functor.map_map]
theorem real_vow (w : Vault Λ) (i d) (u : w.store.1.vowed i = none) : ∃ f : Moulin.F → Lower Λ T N F (Keygen.Links.Vow × Vault Λ),
    (∀ c, Only Plain (f c)) ∧ ∀ x, (w.real N (relay T N F P) C (.inr (.vow i d x)) : Lower Λ T N F _) =
      zero T N F w.store i 31 d >>= fun z => f (x + z).2.2.2 := by
  refine ⟨fun c => note (.read (.inr (.inr (.opening d.1 i d (MoulinUnaided.shareBits c))))) >>= fun r : Keygen.Links.Coins =>
    (fun y : Keygen.Links.Vow => ((y.1, y.2 + MoulinUnaided.shareBits c), { w with store := ({ w.store.1 with
      vowed := update w.store.1.vowed i ((y.1, y.2 + MoulinUnaided.shareBits c), r.2.2.1) }, w.store.2) })) <$>
        note (.read (.inl (Λ.sid d.1, i, r.2.2.1))), fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩, fun x => ?_⟩
  rw [real_eq, keeper, Ring.answer, u]
  dsimp only
  rw [via_bind', Wire.caller, zero_eq, _root_.map_bind, _root_.map_bind]
  rfl

/-! ## A message -/
variable (P G S b) in
def Went (r r' : α × Sheet Λ U) : Prop := r.1 = r'.1 ∧ Pair G r.2 r'.2 ∧ Later P S b r'.2 ∧ ∀ z, S z → r'.2.1 (.inr (.inl z)) ≠ none
theorem went_then (keep : Retains U) (flat : ∀ c, ¬ IsPad c → G c = 0) (pads : ∀ z, S z → IsPad z) {γ : Type} {p p' : Lower Λ T N F γ}
    {Rel : γ → γ → Prop} (u : Coupled (fun r r' => Rel r.1 r'.1 ∧ Pair G r.2 r'.2 ∧ Later P S b r'.2 ∧ ∀ z, S z → r'.2.1 (.inr (.inl z)) ≠ none) 1 0
      (lawWith (sheets U) p a) (lawWith (sheets U) p' b)) {f f' : γ → Lower Λ T N F α} (v : ∀ x x', Rel x x' → f x = f' x' ∧ Only Plain (f x)) :
    Coupled (Went P G S b) 1 0 (lawWith (sheets U) (p >>= f) a) (lawWith (sheets U) (p' >>= f') b) := by
  rw [lawWith_seq, lawWith_seq]
  refine bind_one u fun r r' q => ?_
  obtain ⟨same, plain⟩ := v _ _ q.1
  rw [← same]
  exact (plain_both (P := P) (S := S) keep flat plain q.2.1).mono (fun y y' m =>
    ⟨m.1, m.2.1, q.2.2.1.trans m.2.2, fun z s => m.2.2.keeps z (pads z s) (q.2.2.2 z s)⟩) le_rfl le_rfl
def key (ι : ℕ) : ℕ := if ι = 30 then 31 else ι
variable (N) in
/-- The cells that i reads for its message of round ι. -/
def Near (w : Store Λ) (i : Party) (ι : ℕ) (d : Λ.Hist) (z : Spot Λ) : Prop :=
  ι ∈ [23, 25, 26, 27, 28, 29, 30] ∧ ∃ j, Peer N i j ∧ z = spot w i j (key ι) d
theorem reheld_twice (H H') (p : Steps Λ (Message × Seat Λ)) : reheld H <$> reheld H' <$> p = reheld H <$> p := Functor.map_map ..
theorem serve_prim (x : Keygen.Links.Prim Λ) (w : Vault Λ) :
    ((prim x).serve (keeping N P o e C l) w : Lower Λ T N F _) = keeping N P o e C l (.inr x) w := serve_call ..
theorem serve_pad (w : Vault Λ) (i ι d x) {γ : Type} (f : Padded → Steps Λ γ) :
    ((prim (.pad i ι d x) >>= f).serve (keeping N P o e C l) w : Lower Λ T N F _) =
      zero T N F w.store i ι d >>= fun z => (f (x + (if i = l ∧ ι = 23 then o else 0) + z)).serve (keeping N P o e C l) w := by
  have one : (if i = l ∧ ι = 23 then x + o else x) = x + if i = l ∧ ι = 23 then o else 0 := by split_ifs <;> simp
  rw [serve_seq, serve_prim, ← one]
  exact (congrArg (· >>= _) (real_pad w i ι d _)).trans (bind_map_left ..)
theorem serve_vow (w : Vault Λ) (i d x) {γ : Type} (f : Keygen.Links.Vow → Steps Λ γ) :
    ((prim (.vow i d x) >>= f).serve (keeping N P o e C l) w : Lower Λ T N F _) =
      w.real N (relay T N F P) C (.inr (.vow i d x)) >>= fun r => (f r.1).serve (keeping N P o e C l) r.2 := by
  rw [serve_seq, serve_prim]; rfl
theorem speak_both (keep : Retains U) (flat : ∀ c, ¬ IsPad c → G c = 0) (u : Pair G a b) (s : Seat Λ) {ι : ℕ} (low : 23 ≤ ι) (top : ι ≤ 31)
    (w : Vault Λ) (fresh : ι = 30 → w.store.1.vowed s.me = none) (H H' : Keygen.Whole.Held) (sum : ι ∈ [23, 25, 26, 27, 28, 29, 30] →
      Seat.share T { s with held := H } (key ι) + (if s.me = l ∧ ι = 23 then o else 0) +
        ∑ j, signed s.me j (if Peer N s.me j then G (spot w.store s.me j (key ι) s.hist) else 0) =
      Seat.share T { s with held := H' } (key ι) + if s.me = l' ∧ ι = 23 then o else 0) :
    Coupled (Went P G (Near N w.store s.me ι s.hist) b) 1 0
      (lawWith (sheets U) ((reheld 0 <$> Seat.speak T N { s with held := H } ι).serve (keeping N P o e C l) w) a)
      (lawWith (sheets U) ((reheld 0 <$> Seat.speak T N { s with held := H' } ι).serve (keeping N P o e C l') w) b) := by
  have pads (z) (n : Near N w.store s.me ι s.hist z) : IsPad z := let ⟨_, _, _, q⟩ := n; q ▸ spot_pad ..
  have zero' (m : ι ∈ [23, 25, 26, 27, 28, 29, 30]) := (zero_both (P := P) w.store s.me (key ι) s.hist u).mono
    (Rel' := fun r r' => r.1 = r'.1 + ∑ j, signed s.me j (if Peer N s.me j then G (spot w.store s.me j (key ι) s.hist) else 0) ∧ Pair G r.2 r'.2 ∧
      Later P (Near N w.store s.me ι s.hist) b r'.2 ∧ ∀ z, Near N w.store s.me ι s.hist z → r'.2.1 (.inr (.inl z)) ≠ none)
    (fun r r' v => ⟨v.1, v.2.1, v.2.2.1.mono fun z q => ⟨m, q⟩, fun z ⟨_, j, p, q⟩ => q ▸ v.2.2.2 j p⟩) le_rfl le_rfl
  generalize ∑ j, signed s.me j (if Peer N s.me j then G (spot w.store s.me j (key ι) s.hist) else 0) = gap at sum zero'
  by_cases q : ι = 24 ∨ ι = 31
  · obtain ⟨p, bare, -, eq⟩ := speak_bare (T := T) (N := N) s q
    obtain ⟨plain, same⟩ := serve_plain (P := P) (o := o) (e := e) (C := C) (l := l) (F := F) (N := N) (T := T)
      (p := reheld 0 <$> p) (.map _ (only_mono bare Bare.padless)) l' w
    rw [eq, eq, reheld_twice, reheld_twice, ← same]
    exact (plain_both keep flat plain u).mono (fun r r' v => ⟨v.1, v.2.1, v.2.2, fun z n => by
      have := n.1; simp only [List.mem_cons, List.not_mem_nil, or_false] at this; omega⟩) le_rfl le_rfl
  have m : ι ∈ [23, 25, 26, 27, 28, 29, 30] := by simp only [List.mem_cons, List.not_mem_nil]; omega
  have sum := sum m
  by_cases q' : ι = 30
  · subst q'
    obtain ⟨f, bare, eq⟩ := speak_vow (T := T) (N := N) s
    obtain ⟨g, plain, eq'⟩ := real_vow (T := T) (F := F) (P := P) (C := C) w s.me s.hist (fresh rfl)
    rw [eq, eq, _root_.map_bind, _root_.map_bind, serve_vow, serve_vow, eq', eq', LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]
    refine went_then (Rel := fun x x' => x = x' + gap) keep flat pads (zero' m) fun x x' v => ?_
    have all (c w') := serve_plain (P := P) (o := o) (e := e) (C := C) (l := l) (F := F) (N := N) (T := T)
      (p := reheld 0 <$> f c) (.map _ (only_mono (bare c).1 Bare.padless)) l' w'
    rw [if_neg fun n => absurd n.2 (by decide), if_neg fun n => absurd n.2 (by decide), add_zero, add_zero] at sum
    have same : Seat.share T { s with held := H } 31 + x = Seat.share T { s with held := H' } 31 + x' := by
      rw [v, add_comm x', ← add_assoc]; exact congrArg (· + x') sum
    simp only [reheld_twice, same]
    exact ⟨congrArg _ (funext fun r => (all ..).2), (plain _).bind fun r => (all ..).1⟩
  obtain ⟨f, bare, eq⟩ := speak_pad (T := T) (N := N) s (ι := ι) (by simp only [List.mem_cons, List.not_mem_nil]; omega)
  rw [eq, eq, _root_.map_bind, _root_.map_bind, serve_pad, serve_pad]
  rw [key, if_neg q'] at sum zero'
  refine went_then (Rel := fun x x' => x = x' + gap) keep flat pads (zero' m) fun x x' v => ?_
  have all (c) := serve_plain (P := P) (o := o) (e := e) (C := C) (l := l) (F := F) (N := N) (T := T)
    (p := reheld 0 <$> f c) (.map _ (only_mono (bare c).1 Bare.padless)) l' w
  have same : Seat.share T { s with held := H } ι + (if s.me = l ∧ ι = 23 then o else 0) + x =
      Seat.share T { s with held := H' } ι + (if s.me = l' ∧ ι = 23 then o else 0) + x' := by
    rw [← sum, v, add_comm x', ← add_assoc]
  simp only [reheld_twice, same]
  exact ⟨(all _).2, (all _).1⟩
theorem speak_said (s : Seat Λ) {ι : ℕ} (low : 23 ≤ ι) (top : ι ≤ 31) (H) : Leaves (Said s ι) (Seat.speak T N { s with held := H } ι) ∧
    Only (Quiet fun j => j = s.me ∧ ι = 30) (Seat.speak T N { s with held := H } ι) := by
  by_cases q : ι = 24 ∨ ι = 31
  · obtain ⟨p, bare, said, eq⟩ := speak_bare (T := T) (N := N) s q
    rw [eq]; exact ⟨Hop.leaves_bind said fun _ => id, .map _ (only_mono bare (Bare.quiet _))⟩
  by_cases q' : ι = 30
  · subst q'
    obtain ⟨f, bare, eq⟩ := speak_vow (T := T) (N := N) s
    rw [eq]
    exact ⟨fun c => show Leaves _ (reheld H <$> f c) from Hop.leaves_bind (bare c).2 fun _ => id, ⟨rfl, rfl⟩, fun c => .map _ (only_mono (bare c).1 (Bare.quiet _))⟩
  obtain ⟨f, bare, eq⟩ := speak_pad (T := T) (N := N) s (ι := ι) (by simp only [List.mem_cons, List.not_mem_nil]; omega)
  rw [eq]
  exact ⟨fun c => show Leaves _ (reheld H <$> f c) from Hop.leaves_bind (bare c).2 fun _ => id, trivial, fun c => .map _ (only_mono (bare c).1 (Bare.quiet _))⟩

/-! ## Before the message -/
theorem plain_grows (keep : Retains U) {p : Lower Λ T N F α} (hp : Only Plain p) (t : Sheet Λ U) :
    ∀ r ∈ (lawWith (sheets U) p t).support, Grows (known P t.2) (known P r.2.2) :=
  of_coupled ((plain_both (P := P) (G := 0) (S := fun _ => False) keep (fun _ _ => rfl) hp ⟨fun z => by
    rw [show plus ((0 : Spot Λ → Padded) z) = id from funext plus_zero, Option.map_id]; rfl, fun _ _ => rfl, rfl⟩).mono
    (Rel' := fun r _ => Grows (known P t.2) (known P r.2.2)) (fun _ _ v => v.2.1.low ▸ v.2.2.grows) le_rfl le_rfl)
theorem law_views (p : Keygen.Whole.Code α) (w : Vault Λ) (t : Sheet Λ U) :
    lawWith (sheets U) ((p.via fun z => (.ask (.inl z) .ret : Steps Λ _)).serve (keeping N P o e C l) w) t =
      (lawWith (low U) (p.via (Back.Gather.lift (P := P))) t.2).map fun r => ((r.1, w), t.1, r.2) := by
  have one {γ : Type} (q : Below T N F γ) (t : Sheet Λ U) : lawWith (sheets U) (q.via fun x => call (Sum.inl x)) t =
      (lawWith (low U) q t.2).map fun r => (r.1, t.1, r.2) := by
    rw [lawWith_via]
    exact (lawWith_abs (h := low U) (fun l => (t.1, l)) (fun x l => by rw [lawWith_call, sheets_left]) q t.2).symm
  induction p generalizing t with
  | ret x => exact Eq.symm (PMF.pure_map ..)
  | draw μ k ih => exact (congrArg _ (funext fun x => ih x t)).trans (PMF.map_bind ..).symm
  | ask z k ih =>
    have call' : (keeping N P o e C l (.inl z) w : Lower Λ T N F _) = (·, w) <$> (Back.Gather.lift (P := P) z).via fun x => call (Sum.inl x) := by
      rw [keeping, real_eq]
      · rcases z with z | z <;> exact Functor.map_map ..
      all_goals nofun
    refine (lawWith_seq _ (keeping N P o e C l (.inl z) w) (fun r => ((k r.1).via _).serve _ r.2) t).trans (Eq.trans ?_
      (congrArg (PMF.map _) (lawWith_seq _ (Back.Gather.lift (P := P) z) (fun u => (k u).via Back.Gather.lift) t.2)).symm)
    rw [call', lawWith_map, one, PMF.map_comp, PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun r => ih r.1 (t.1, r.2))
variable (P C) in
/-- What the tests before a message give, for the state a, the stores w and w', and the fixed answers at l. -/
inductive Came (a : Seat Λ) (w w' : Vault Λ) (l : Low U) : Result Λ ⊕ Seat Λ × ℕ → Prop
  | still (s : Stays (fun _ => False) w w') : Came a w w' l (.inl (none, none, a))
  | stop (s : Stays (fun _ => False) w w') (r : 22 ≤ a.round) : Came a w w' l (.inl (none, none, { a with round := 0 }))
  | store (s : Stays (fun _ => False) w w') (m p a') (r : a.round = 31) (r' : a'.round = 32) (me : a'.me = a.me) :
      Came a w w' l (.inl (some m, some p, a'))
  | speak (s ι) (me : s.me = a.me) (r : ι = a.round + 1) (low : 23 ≤ ι) (top : ι ≤ 31) (v : Views (known P l) s.hist.2 ι s.view)
      (vowed : w'.store.1.vowed = w.store.1.vowed) (out : w'.store.2 a.me ⊆ C ∨ w'.store.2 a.me = w.store.2 a.me)
      (others : ∀ j, j ≠ a.me ∨ a.round ≠ 22 → w'.store.1.names j = w.store.1.names j ∧ w'.store.2 j = w.store.2 j) :
      Came a w w' l (.inr (s, ι))
theorem before_came (keep : Retains U) (x : Seat Λ) (r : Order Λ) (w : Vault Λ) (t : Sheet Λ U) (blank : x.round = 22 → x.view = .start)
    (now : 23 ≤ x.round → x.round ≤ 31 → Views (known P t.2) x.hist.2 x.round x.view) :
    ∀ y ∈ (lawWith (sheets U) ((before T N loads x r).serve (keeping N P o e C l) w) t).support, Came P C x w y.1.2 y.2.2 y.1.1 := by
  intro y hy
  have stays {p : Steps Λ (Result Λ ⊕ Seat Λ × ℕ)} (u : Only Bare p) {y} (hy : y ∈ (lawWith (sheets U) (p.serve (keeping N P o e C l) w) t).support) :
      Stays (fun _ => False) w y.1.2 := lawWith_leaves (serve_stays (only_mono u (Bare.quiet _)) w) _ y hy
  rcases r with ⟨name, past, names, keys⟩ | ⟨p, sealed, tags⟩
  · rw [before] at hy
    by_cases q : x.round ≠ 22
    · rw [if_pos q] at hy; rw [mem_lawWith_pure.1 hy]; exact .still ⟨rfl, rfl, fun _ _ => rfl⟩
    rw [if_neg q] at hy
    have r := not_not.1 q
    let w₁ : Vault Λ := { w with store := ({ w.store.1 with names := update w.store.1.names x.me names, keys := update w.store.1.keys x.me keys },
      update w.store.2 x.me {j ∈ C | keys j ≠ 0}) }
    have bare : Only Bare (if x.me.val < T then Keygen.Links.masks <$> prim (.masks x.me name) else pure x.draw : Steps Λ _) := by
      split_ifs; exacts [⟨trivial, fun _ => trivial⟩, trivial]
    rw [serve_seq] at hy
    replace hy : y ∈ (lawWith (sheets U) (Prog.serve (keeping N P o e C l) _ w₁) t).support := hy
    rw [serve_map] at hy
    obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hy
    obtain ⟨s₁, s₂, s₃⟩ := lawWith_leaves (serve_stays (S := fun _ => False) (only_mono bare (Bare.quiet _)) w₁) _ z hz
    refine .speak _ _ rfl (by omega) le_rfl (by omega) (by dsimp only; rw [blank r]; exact .start past) (funext fun j => s₃ j id)
      (.inl (by dsimp only; rw [s₂]; dsimp only [w₁]; rw [update_self]; exact filter_subset ..)) fun j n => ?_
    have n := n.resolve_right q
    dsimp only
    rw [s₁, s₂]
    exact ⟨update_of_ne n .., update_of_ne n ..⟩
  have all := stays (before_reply x p sealed tags) hy
  rw [before] at hy
  rcases q : x.view.take x.round ((p.cut N).reply 0 0 0 0 0) with _ | next <;> rw [q] at hy
  · rw [mem_lawWith_pure.1 hy]; exact .still ⟨rfl, rfl, fun _ _ => rfl⟩
  have range := take_range q
  rw [Option.elim_some, serve_seq] at hy
  obtain ⟨y₁, h₁, hy⟩ := mem_lawWith_seq.1 hy
  by_cases ok : ¬ y₁.1.1
  · rw [if_pos ok] at hy; rw [mem_lawWith_pure.1 hy] at all ⊢; exact .stop all range.1
  rw [if_neg ok, serve_seq] at hy
  obtain ⟨y₂, h₂, hy⟩ := mem_lawWith_seq.1 hy
  rw [serve_seq] at hy
  obtain ⟨y₃, h₃, hy⟩ := mem_lawWith_seq.1 hy
  have g₁ := plain_grows (P := P) keep (serve_plain (only_mono (bare_hear ..) Bare.padless) l w).1 _ y₁ h₁
  have g₂ := plain_grows (P := P) keep (serve_plain (p := if x.round = 28 then x.gather T N else pure x.points) (by
    split_ifs; exacts [only_mono (bare_gather _) Bare.padless, trivial]) l _).1 _ y₂ h₂
  have g₃ := plain_grows (P := P) keep (serve_plain (only_mono (bare_views _) Bare.padless) l _).1 _ y₃ h₃
  rw [law_views] at h₃
  obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 h₃
  have takes := (takes_of_mem q hv).1
  dsimp only [last] at hy g₃
  split_ifs at hy with c c'
  · rw [serve_map] at hy
    obtain ⟨z, -, rfl⟩ := mem_lawWith_map.1 hy
    exact .store all _ _ _ c' rfl rfl
  · rw [mem_lawWith_pure.1 hy] at all ⊢
    have low : x.round ≠ 22 := fun n => by rw [n] at q; cases p <;> cases q
    exact .speak _ _ rfl rfl (by omega) (by omega) (.next ((now (by omega) range.2).mono (g₁.trans (g₂.trans g₃))) takes)
      (funext fun j => all.2.2 j id) (.inr (congrFun all.2.1 _)) fun j _ => ⟨congrFun all.1 j, congrFun all.2.1 j⟩
  · rw [mem_lawWith_pure.1 hy] at all ⊢; exact .stop all range.1
end Graupel.Adaptive.Keygen.RoundsBack.Carry

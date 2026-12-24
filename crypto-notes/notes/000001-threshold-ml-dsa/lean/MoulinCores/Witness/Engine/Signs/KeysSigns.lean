import MoulinCores.Witness.Engine.Signs.KeysAfter

/-! # Second kind on keys: the steps after the message give the signature -/
noncomputable section
namespace MoulinCores.Run.Signs.Keys
open Common Common.KeyOnly Finset Function Classical Wire Wire.Witness Wire.Witness.Run Wire.Outer Wire.Relay SeedEngine Run.Honest Run.Honest.At
open MoulinCores.Honest
open Run.Honest.Late (Five refusing reply clerk_call)
open Run.Keyed (Later Home Slotted)
variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f} {K : F.Supply ∅ C'} {L : Later K} {B σ α : Type} {RB : B → Type} {c : p.Crew}
  {ν : Vec 5 Short → PMF Pair} {N : Counts} {H : Bytes → Out} {T : (z : Wire.Table F.rings) → z.Val} {h : (z : K.Port B) → σ → PMF (z.Ans RB × σ)} {key : Key}
  {k : Sym2 p.Party → L.Key} {dg : ℕ → F.Dg} {str : Sets p.Party p.f → (d : F.Dg) → K.streams.long.Out (L.release d)} {h₀ : F.rings.Holds} {l₀ : List Bytes}
  {V : Vault p} {lead : High} {u : σ}

theorem clerk_ask (named marks n i) (Y : Tally F.rings) (s) : under (onKeys L ν N H T h key) (clerk c named marks) (.inr (.act n (.ask i))) (Y, s) =
    .pure (some (some (unlocked (fun z => T (.hash z)) c univ (n, i) (Y.last (n, i)) (Y.sum (.release (n, i) (Y.last (n, i)))))), Y, s) := by
  have look (z : Wire.Hash F.rings) (hz : s.1.desk.Answers z) :
      lawWith (onKeys L ν N H T h key) (play (.inr (.hash z))) s = .pure (some (T (.hash z)), s) := by
    rw [play, lawWith_call, onKeys_look L ν N H T h key z s hz]
  have wrap (a v j k) : lawWith (onKeys L ν N H T h key) ((fun o : Option (Fin (p.f + 1) → F.rings.Λ .pass) => o.getD 0) <$>
      play (.inr (.hash (wrapAt a v j k)))) s = .pure (T (.hash (wrapAt a v j k)), s) :=
    (lawWith_map ..).trans ((congrArg (PMF.map _) (look (wrapAt a v j k) trivial)).trans (PMF.pure_map ..))
  have lock (a v j k) : lawWith (onKeys L ν N H T h key) ((fun o : Option (Vec 5 Fq) => o.getD 0) <$>
      play (.inr (.hash (.lock a v j k)))) s = .pure (T (.hash (.lock a v j k)), s) :=
    (lawWith_map ..).trans ((congrArg (PMF.map _) (look (.lock a v j k) trivial)).trans (PMF.pure_map ..))
  simp only [under, clerk, takeOff, lawWith_map, lawWith_seq]
  rw [lawWith_each_pure _ _ _ _ fun _ => wrap .., PMF.pure_bind, lawWith_each_pure _ _ _ _ fun _ => lock .., PMF.pure_bind, lawWith_pure,
    PMF.pure_map, PMF.pure_map]
  rfl
variable (L c N H T key k dg str) in
/-- The clerk beside the game on messages, where the marks of each call are the points of the pieces. -/
def marking : (x : Bytes ⊕ MoulinCores.Call p) → Tally F.rings × State (R := F.rings) →
    PMF (Two (fun _ => Out) MoulinCores.Call.Reply x × Tally F.rings × State (R := F.rings))
  | .inl z, t => .pure (H z, t)
  | .inr x, t => onClerk H (tables L c T k dg str) C'.1 N key c (fun _ => default) (marksFor L c N H dg str x t.2.1.book) (.inr x) t
theorem tie_runs (slots : Slotted F.rings) (rd : Reads L h str u) {U : Adversary p α} (hA : Only c 2 U) (marks) (Y : Tally F.rings) {s t}
    (a : Tie L c key k dg str h₀ l₀ V lead u s t) :
    Joint (fun r r' => r.1 = r'.1 ∧ Tie L c key k dg str h₀ l₀ V lead u r.2.2 r'.2.2)
      (lawWith (under (onKeys L ν N H T h key) (clerk c (fun _ => default) marks)) U (Y, s)) (lawWith (marking L c N H T key k dg str) U (Y, t)) := by
  refine (mirror_only (H := H) (Rel := fun s t => s.1 = t.1 ∧ Tie L c key k dg str h₀ l₀ V lead u s.2 t.2) (fun z s => ?_) (fun _ _ => rfl)
    (fun x ⟨Y, s⟩ ⟨Y', t⟩ hx ⟨e, a⟩ => ?_) hA ⟨rfl, a⟩).mono fun _ _ ⟨a, _, b⟩ => ⟨a, b⟩
  · simp only [under, clerk, lawWith_map, play, lawWith_call]
    rw [onKeys_hash, PMF.pure_map, PMF.pure_map]
  · obtain rfl : Y = Y' := e
    rcases hx with ⟨j, hj, y, rfl⟩ | hx
    · have no : ¬ Asks (.act 2 (y.act j)) := by cases y <;> exact not_false
      rw [clerk_call _ _ _ no, marking, onClerk_call _ _ _ _ _ _ _ _ no]
      exact .map _ _ ((a.step slots rd hj y _ marks).mono fun _ _ ⟨a, b⟩ => ⟨by rw [a], by rw [a], b⟩)
    · cases x with
      | act n x =>
        cases x with
        | ask i => rw [clerk_ask, marking, onClerk_ask]; exact .pure ⟨rfl, rfl, a⟩
        | _ => exact hx.elim
      | _ => exact hx.elim

/-- **After the message,** on keys. -/
theorem signsAt {ε : ℝ} {s : Home L} (msg : Bytes) (ok : p.Ok) (hR : F.rings.Ok ε) (t : 1 ≤ N.tries) (t' : 1 ≤ N.tests) (ht : KeyTest key.2.1)
    (a : ReadyAt c key 2 none h₀ s.toHome V lead) (hs : Holds L c k dg s) (rd : Reads L h str u) :
    ∀ r ∈ (lawWith (step L ν N H T h key) (((afterAt c 2 key.pub msg lead).via (lateOn _ _)).via (lift K)) (s, u)).support,
      msg ∈ r.2.1.desk.book.signed ∧ (Pass H key msg V → r.1 = some (sigOf H key msg V)) := by
  intro r hr
  obtain ⟨j₀, hj₀⟩ := signers_nonempty ok c
  let v : Choices p := ⟨c, 0, 0, ⟨Pi.single j₀ 1, 0⟩, default⟩
  have S : hon v ∅ = p.signers c := Finset.sdiff_empty
  obtain ⟨Bk, V₀, y₀, ⟨pr, ⟨q₃, q₄, q₅⟩, -⟩, sg, tied⟩ := exists_start (key := key) (cd := none) H (tables L c T k dg str) v ok hR C'.2 (.inl ⟨rfl, rfl, t⟩) t'
    (by rw [S]; exact (Finset.sum_pi_single' ..).trans (if_pos hj₀)) ht h₀
  let V' : Vault p := { V with tries := Function.update V₀.tries (2, 0) { V.tries (2, 0) with
    plan := { (V.tries (2, 0)).plan with honest := hon v ∅ }, entered := hon v ∅ } }
  have e' : V'.tries (2, 0) = { V.tries (2, 0) with plan := { (V.tries (2, 0)).plan with honest := hon v ∅ }, entered := hon v ∅ } := by
    simp only [V', Function.update_self]
  let y : Name → p.Party → Vec 5 Fq := Function.update y₀ (2, 0) fun j => if j ∈ hon v ∅ then s.noise (2, 0) j else 0
  have ey (j) : y (2, 0) j = if j ∈ hon v ∅ then s.noise (2, 0) j else 0 := by simp only [y, Function.update_self]
  have tie := tied V' y lead (fun a ha => ⟨Function.update_of_ne ha .., Function.update_of_ne ha ..⟩) (by rw [e']) (by rw [e']; exact a.noise.1)
    (by rw [e']) (by rw [e', S]; exact a.noise.2.trans (Finset.sum_congr rfl fun j hj => ((ey j).trans (if_pos (S ▸ hj))).symm))
    fun j n => (ey j).trans (if_neg n)
  have va : Wire.values key ({ lead := Function.update 0 (2, 0) lead } : Wire.Desk F.rings) V' (2, 0) (0, 0) =
      Wire.values key { lead := Function.update 0 (2, 0) lead } V (2, 0) (0, 0) := by simp only [Wire.values, e']; rfl
  obtain ⟨⟨q₁, rq, -⟩, -, lc⟩ := id pr
  have twin : Tie L c key k dg str h₀ s.desk.book.signed V' lead u (s, u) (deskOf 2 h₀ Bk lead, V', y) :=
    ⟨⟨rfl, ⟨⟨a.key', q₁⟩, ⟨a.requests, ⟨_, rq.1, rfl, rfl, fun _ => rfl⟩, _, rq.2, rfl⟩,
      fun j hj => ⟨(a.held j hj).2.2.2.trans (lc j (S ▸ hj)).2.symm, fun _ _ e => by
        cases (a.held j hj).2.2.2.symm.trans e; rfl⟩,
      fun j hj z hz => by
        rcases hz with rfl | rfl | ⟨b, rfl⟩
        exacts [(a.held j hj).1.trans ((lc j (S ▸ hj)).1.2.2 (Nat.zero_le _)).symm, (a.held j hj).2.1.trans (lc j (S ▸ hj)).1.1.symm,
          ((a.held j hj).2.2.1 b).trans ((lc j (S ▸ hj)).1.2.1 b (Nat.zero_le _)).symm],
      a.quiet.1.trans (congrFun q₃ _).symm, a.quiet.2.1.trans (congrFun q₄ _).symm, ⟨a.quiet.2.2.1.trans (congrFun q₅ _).symm, fun j w e => by
        cases (congrFun a.quiet.2.2.1 j).symm.trans e⟩,
      by rw [deskOf, sg]; exact List.nil_subset _, List.Subset.refl _⟩, ⟨rfl, a.quiet.2.2.2.2.1⟩, ⟨rfl, rfl⟩, ⟨a.named.1, a.named.2, rfl⟩,
      fun j hj => ⟨(a.points j hj).1, va ▸ (a.points j hj).2, (ey j).trans (if_pos (S ▸ hj))⟩⟩, nofun, hs, rfl⟩
  rw [afterAt, via_via, lawWith_via] at hr
  change r ∈ (lawWith (onKeys L ν N H T h key) _ _).support at hr
  rw [lawWith_map, lawWith_serve, PMF.map_comp] at hr
  obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨μ, m₁, m₂, rel⟩ := tie_runs (ν := ν) (N := N) (H := H) (T := T) hR.slots rd (only_second key.pub msg)
    (Frame.unmarked _) { lead := Function.update 0 (2, 0) lead } twin
  obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 (m₁ ▸ ho :)
  obtain ⟨e₁, tw⟩ := rel x hx
  obtain ⟨w, hw, good, -, sg'⟩ := (mirror (Rel := Rel (tables L c T k dg str) C'.1 N key c (2, 0)) (Last := fun s t => t.2.2.1 = s.2 ∧ t.2.1.book.signed = s.1.signed)
    (onSteps_hash H N key) (K := marking L c N H T key k dg str) (fun _ _ => rfl) (fun _ _ h => ⟨h.1, by rw [h.2.book]⟩)
    (fun _ ⟨_, _⟩ ⟨_, _, _, _⟩ hx ⟨e, h⟩ => by cases e; exact h.step ok hR C'.2 t' hx)
    (fun _ ⟨_, _⟩ ⟨_, _, _, _⟩ hx ⟨e, h⟩ => by cases e; exact h.ask ok hR C'.2 hx) (fine_second (p.signers c) key.pub msg)
    (s := (Bk, V')) (t := (_, deskOf 2 h₀ Bk lead, V', y)) ⟨rfl, tie⟩).right (m₂ ▸ (PMF.mem_support_map_iff ..).2 ⟨x, hx, rfl⟩ :)
  have same : onSteps H N key = MoulinCores.Honest.host (p := p) H key N ∅ := by
    unfold onSteps MoulinCores.Honest.host
    congr 1 <;> funext x s <;> rcases x with x | x <;> rfl
  obtain ⟨-, sig, -, out⟩ := second_ends (v := v) ok (Nat.zero_le _) t' pr V' w (by rw [S, ← same]; exact hw)
  have ch : chal H key msg V' 2 = chal H key msg V 2 := by simp only [chal, e']
  have so : sigOf H key msg V' 2 = sigOf H key msg V 2 := by simp only [sigOf, ch, e']
  refine ⟨tw.twin.near.signed (sg' ▸ sig), fun pass => ?_⟩
  have := out (by simpa only [Pass, ch, so, Vault.low, Vault.masked, e'] using pass)
  exact e₁.trans ((good (this ▸ nofun)).trans (this.trans (congrArg some so)))

end MoulinCores.Run.Signs.Keys

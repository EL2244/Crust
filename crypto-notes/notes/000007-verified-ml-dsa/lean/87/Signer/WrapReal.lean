import Signer.WrapSign
/-! The specification on streams against the signer over seeds and masks from the oracle. -/
namespace MlDsa.Signer.Sd
open Skel Skel.Q Skel.Dist Classical Spec
open Problems (Y Env Key Rho Mat bytesOf rhoBytes tOf unifT envLaw)
open Cover (Rets)

attribute [local irreducible] upTo runTo keygen tOf Problems.Key.pk Problems.tab skAt pattern
def afterMake (ξ : Seed) (w : World) (l : Events) : Ans × World :=
  (.seen (l.map outside), { w with seeds := w.seeds ++ [bytesOf ξ], keys := w.keys ++ [reply l], fault := w.fault || l.any (·.isFault) })
/-- The step with the seed ξ. -/
noncomputable def stepX (ξ : Seed) (w : World) : Cmd → Orc (Ans × World)
  | .make => if w.keys = [] then (keygen (bytesOf ξ)).map (afterMake ξ w) else .ret (.seen [], w)
  | .again _ | .expose _ => Prog.fail
  | c => step exec w c
theorem early_seed {G : Reg XQ Y} (O : XQ → Y) (g : Forgery × World → Rat) (A : AdvQ G) (v : G.V) :
    (unifT Seed).E (fun ξ => ev O g (A.via (stepX ξ) (fun _ => []) {}) v) = ev O g (A.via step1 (fun _ => []) {}) v := by
  refine early (places_unit (mass_unif Problems.PF.univ_ne)) O stepX step1 (fun w _ => w.keys ≠ []) (fun _ _ => True) (fun _ => 0)
    (fun _ _ _ _ _ => trivial) (fun w q m _ => ?_) g A (budget_none A) trivial v
  cases q with
  | xof p => exact .inl ⟨step exec w (.xof p), fun _ => ⟨trivial, fun _ c => c⟩, fun _ _ => rfl, fun _ => rfl⟩
  | sign g quick ext msg rnd =>
    refine .inl ⟨step exec w (.sign g quick ext msg rnd), ?_, fun _ _ => rfl, fun _ => rfl⟩
    simp only [step]
    split
    · exact Cover.rets_map _ fun _ => ⟨trivial, fun _ c => c⟩
    · exact ⟨trivial, fun _ c => c⟩
  | again g => exact .inl ⟨Prog.fail, fun b => b.elim, fun _ _ => rfl, fun _ => rfl⟩
  | expose g => exact .inl ⟨Prog.fail, fun b => b.elim, fun _ _ => rfl, fun _ => rfl⟩
  | make =>
    by_cases c : w.keys = []
    · refine .inr ⟨(), fun ξ => stepX ξ w .make, trivial, fun x => x c, fun ξ => ?_, fun _ _ => rfl, fun g => ?_⟩
      · simp only [stepX, if_pos c]
        exact Cover.rets_map _ fun _ => ⟨⟨trivial, fun _ x => absurd c x⟩, by simp [afterMake]⟩
      · simp only [step1, stepX, if_pos c]; rfl
    · exact .inl ⟨.ret (.seen [], w), ⟨trivial, fun _ c => c⟩, fun _ _ => by simp only [stepX, if_neg c],
        fun _ => by simp only [step1, if_neg c]⟩

variable (E : Env) (h : XQ → Y) (ρ : Rho) (s : Nat → Int) (K : Bytes)
/-- The key stands, the memo holds the attempts that the table gives, and each attempt belongs to a call in the log. -/
structure Keyed (w : World) (z : Both × MSt Nm Y) : Prop where
  keys : w.keys = [((keyAt E ρ s).pk, skAt E ρ s K (h (hpt (keyAt E ρ s).pk)))]
  made : z.1.1.made = true
  tr : z.1.1.tr = some (h (hpt (keyAt E ρ s).pk))
  memo : ∀ rnd μ l, z.1.1.memo.lookup (rnd, bytesOf μ) = some l → l = viewsAt E h ρ s K (rnd, μ)
  used : ∀ p ∈ z.2.used, (z.1.1.memo.lookup (p.1, bytesOf p.2)).isSome
  log : ∀ e ∈ z.1.2, ∃ p : Nm, e.1 = { μ := bytesOf p.2 } ∧ e.2 ∈ viewsAt E h ρ s K p ∧
    ∃ f ∈ w.log, f.1 = 0 ∧ muOf h (h (hpt (keyAt E ρ s).pk)) f.2.1 f.2.2.1 = bytesOf p.2 ∧ f.2.2.2 = sigAt E h ρ s K p ∧ (f.2.1 = false → f.2.2.1 ≠ [])
def Tied (w : World) (z : Both × MSt Nm Y) : Prop :=
  (w.keys = [] ∧ z.1.1.made = false ∧ z.1.1.tr = none ∧ z.1.1.memo = [] ∧ z.1.2 = [] ∧ z.2.used = []) ∨
  (w.keys = [([], [])] ∧ z.1.1.made = true ∧ z.1.1.tr = none) ∨ Keyed E h ρ s K w z

variable {E h ρ s K} {O : XQ → Y} {pad : Orc.Pad}
theorem bytes_inj {a b : Y} (e : bytesOf a = bytesOf b) : a = b := by rw [← Orc.bytes_decode a, e, Orc.bytes_decode]
theorem Keyed.push {w : World} {t : Top} {l} {m m' : MSt Nm Y} (k : Keyed E h ρ s K w ((t, l), m)) (rnd : Seed) (μ : Y) (f) (b : Bool)
    (hf : f.1 = 0 ∧ muOf h (h (hpt (keyAt E ρ s).pk)) f.2.1 f.2.2.1 = bytesOf μ ∧ f.2.2.2 = sigAt E h ρ s K (rnd, μ) ∧ (f.2.1 = false → f.2.2.1 ≠ []))
    (hu : ∀ p ∈ m'.used, p = (rnd, μ) ∨ p ∈ m.used) (l' : List (Req × View))
    (hl : ∀ e ∈ l', e ∈ l ∨ (e.1 = { μ := bytesOf μ } ∧ e.2 ∈ viewsAt E h ρ s K (rnd, μ))) :
    Keyed E h ρ s K { w with log := f :: w.log, fault := b }
      (({ t with memo := ((rnd, bytesOf μ), viewsAt E h ρ s K (rnd, μ)) :: t.memo }, l'), m') := by
  refine ⟨k.keys, k.made, k.tr, fun r ν x e => ?_, fun p hp => ?_, fun e he => ?_⟩
  · rw [List.lookup_cons] at e
    split at e
    · next c =>
      obtain ⟨c₁, c₂⟩ := Prod.mk.inj (eq_of_beq c)
      rw [c₁, bytes_inj c₂]; exact (Option.some.inj e).symm
    · exact k.memo r ν x e
  · show (List.lookup _ (_ :: _)).isSome
    rw [List.lookup_cons]
    split
    · rfl
    · next c =>
      rcases hu p hp with rfl | x
      · simp at c
      · exact k.used p x
  · rcases hl e he with x | x
    · obtain ⟨p, a, b, f', c, d⟩ := k.log e x
      exact ⟨p, a, b, f', List.mem_cons_of_mem _ c, d⟩
    · exact ⟨(rnd, μ), x.1, x.2, f, List.mem_cons_self, hf⟩
theorem pk_cons (k : Key) : ∃ a l, k.pk = a :: l := by
  have := (Orc.pk_facts k).1
  cases e : k.pk with
  | nil => rw [e] at this; cases this
  | cons a l => exact ⟨a, l, rfl⟩

theorem gives_turn {U : Orc ((Ans × Both) × MSt Nm Y)} {a t m} (x : Gives h U ((a, t), m)) :
    Gives h (U.map fun a => (a.1.1, (a.1.2, a.2))) (a, (t, m)) := x.map _
theorem sign_step (T : Tab E O h) (hs : Problems.Short s) (hK : K.length = 32) {w : World} {z : Both × MSt Nm Y} (k : Keyed E h ρ s K w z)
    (pats short tr₀) (quick ext : Bool) (msg : Octets) (rnd : Seed) : ∃ a w' z', Keyed E h ρ s K w' z' ∧
      Gives O (step exec w (.sign 0 quick ext msg rnd)) (a, w') ∧
      Gives h (comb E pad ρ s (preK Nm.enc K) mskS pats short tr₀ z (.sign 0 quick ext msg rnd)) (a, z') := by
  obtain ⟨⟨⟨md, tr, memo⟩, l⟩, m⟩ := z
  obtain rfl : tr = _ := k.tr
  obtain ⟨a₀, l₀, e₀⟩ := pk_cons (keyAt E ρ s)
  have st : step exec w (.sign 0 quick ext msg rnd) = (sign quick ext (skAt E ρ s K (h (hpt (keyAt E ρ s).pk))) msg.nat (bytesOf rnd)).map
      fun l => (.seen (l.map outside), { w with log := (0, ext, msg.nat, (reply l).1) :: w.log, fault := w.fault || l.any (·.isFault) }) := by
    simp only [step, k.keys]
    rw [e₀]; rfl
  rw [st]
  simp only [comb, sgn]
  by_cases c : ext = true ∧ msg.nat.length ≠ 64 ∨ ¬ ext = true ∧ msg.nat = []
  · rw [if_pos c]
    refine ⟨_, _, ((_, l), m), ?_, Gives.map (x := ([.reply [] []] : Events)) (by unfold sign; rcases c with c | c; (rw [if_pos c.1, if_neg c.2]; rfl); (rw [if_neg c.1, if_pos c.2]; rfl)) _,
      gives_turn rfl⟩
    exact ⟨k.keys, k.made, k.tr, k.memo, k.used, fun e he => by
      obtain ⟨p, a, b, f', c, d⟩ := k.log e he
      exact ⟨p, a, b, f', List.mem_cons_of_mem _ c, d⟩⟩
  · rw [if_neg c]
    obtain ⟨μ, e, g⟩ : ∃ μ : Y, muOf h (h (hpt (keyAt E ρ s).pk)) ext msg.nat = bytesOf μ ∧ Gives h
        ((if ext = true then Prog.ret (Orc.chunk msg.nat 0) else upH (hpt (bytesOf (h (hpt (keyAt E ρ s).pk)) ++ msg.nat))).via
          (svc (preK Nm.enc K) mskS) m) (μ, m) := by
      cases ext with
      | false => exact ⟨_, rfl, rfl⟩
      | true => exact ⟨_, (chunk_msg (Classical.not_not.1 fun x => c (.inl ⟨rfl, x⟩))).symm, rfl⟩
    have hm : ext = false → msg.nat ≠ [] := fun x y => c (.inr ⟨by rw [x]; decide, y⟩)
    have sp := (sign_gives (ρ := ρ) T hs hK quick ext rnd msg.nat μ e hm).map fun l =>
      ((.seen (l.map outside), { w with log := (0, ext, msg.nat, (reply l).1) :: w.log, fault := w.fault || l.any (·.isFault) }) : Ans × World)
    have hf := fun b => k.push rnd μ (0, ext, msg.nat, (reply (.reveal (rhoBytes ρ) :: events quick
      ((viewsAt E h ρ s K (rnd, μ)).map (passOf E (keyAt E ρ s))))).1) b ⟨rfl, e, reply_events .., hm⟩ (m' := m) (fun _ x => .inr x) l fun _ x => .inl x
    cases x : memo.lookup (rnd, bytesOf μ) with
    | some vs =>
      obtain rfl := k.memo rnd μ vs x
      refine ⟨_, _, _, hf _, sp, gives_turn (gives_via h g ?_)⟩
      simp only [x]; rfl
    | none =>
      have u : (rnd, μ) ∉ m.used := fun y => by have := k.used _ y; rw [show List.lookup _ memo = _ from x] at this; cases this
      obtain ⟨j, lp⟩ := loop_served E h ρ s K μ (h (hpt (K ++ Nm.enc (rnd, μ)))) (fun v => (passOf E (keyAt E ρ s) v).stops)
        ((rnd, μ) :: m.used) 1024 0 (by decide)
      refine ⟨_, _, ((_, ((viewsAt E h ρ s K (rnd, μ)).map fun v => ({ μ := bytesOf μ }, v)).reverse ++ l), 
          ⟨(rnd, μ) :: m.used, some (h (hpt (K ++ Nm.enc (rnd, μ)))), j⟩),
        k.push rnd μ _ _ ⟨rfl, e, reply_events .., hm⟩ (fun p y => List.mem_cons.1 y) _ fun a y => ?_, sp, gives_turn (gives_via h g ?_)⟩
      · rcases List.mem_append.1 y with y | y
        · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 y)
          exact .inr ⟨rfl, hv⟩
        · exact .inl y
      · simp only [x, Prog.via, svc, if_neg u, preK, Prog.map, Prog.bind, Gives]
        exact gives_via h lp rfl

theorem real_step (T : Tab E O h) (hO : ∀ p, O p = (Orc.known E pad p).getD (h p)) {ξ : Seed} {ss : List Bytes}
    (e : Gives h (seedsOf (bytesOf ξ)) (ρ, K, ss)) {w : World} {z : Both × MSt Nm Y} (k : Tied E h ρ (secret ss) K w z) (q : Cmd)
    (hq : ∀ g, q ≠ .again g ∧ q ≠ .expose g) : ∃ a w' z', Tied E h ρ (secret ss) K w' z' ∧ Gives O (stepX ξ w q) (a, w') ∧ Gives h (comb E pad ρ (secret ss) (preK Nm.enc K) mskS
      (ss.map pattern) (Short (ss.map Fips.halves)) (h (hpt (keyAt E ρ (secret ss)).pk)) z q) (a, z') := by
  obtain ⟨hK, kg⟩ := keygen_gives T (Problems.PF.bytesOf_length ξ) e
  cases q with
  | again g => exact absurd rfl (hq g).1
  | expose g => exact absurd rfl (hq g).2
  | xof p =>
    refine ⟨.y (O p), w, z, k, rfl, ?_⟩
    rw [hO]
    simp only [comb, sgn]
    cases Orc.known E pad p <;> rfl
  | make =>
    rcases k with k | k | k
    · obtain ⟨⟨t, l⟩, m⟩ := z
      obtain ⟨k1, k2, k3, k4, k5, k6⟩ := k
      have r := fun l' => reply_reveals (rhoBytes ρ :: ss.map pattern) l'
      have sx : ∀ l', Gives O (keygen (bytesOf ξ)) l' → Gives O (stepX ξ w .make) ((afterMake ξ w l').1, (afterMake ξ w l').2) :=
        fun l' x => by rw [show stepX ξ w .make = _ from if_pos k1]; exact x.map (afterMake ξ w)
      have sh : ∀ l' : Events, (afterMake ξ w ((.reveal (rhoBytes ρ) :: ss.map fun s => .reveal (pattern s)) ++ l')).1 =
          .seen ((.reveal (rhoBytes ρ) :: (ss.map pattern).map .reveal) ++ l'.map outside) := fun l' => by
        simp only [afterMake, List.map_append, List.map_cons, List.map_map]; rfl
      have ky : ∀ l' : Events, (afterMake ξ w ((.reveal (rhoBytes ρ) :: ss.map fun s => .reveal (pattern s)) ++ l')).2.keys =
          [reply l'] := fun l' => by
        have := r l'
        rw [List.map_cons, List.map_map] at this
        simp only [afterMake, k1, List.nil_append]
        exact congrArg (fun x => [x]) this
      have md : ¬ t.made = true := by rw [show t.made = false from k2]; exact Bool.false_ne_true
      by_cases c : Short (ss.map Fips.halves)
      · rw [if_pos c] at kg
        refine ⟨_, _, (({ t with made := true }, l), m), .inr (.inl ⟨ky [.reply [] []], rfl, k3⟩), sx _ kg, ?_⟩
        rw [sh]
        simp only [comb, sgn, if_neg md, if_pos c]
        exact gives_turn rfl
      · rw [if_neg c] at kg
        refine ⟨_, _, (({ t with made := true, tr := some _ }, l), m),
          .inr (.inr ⟨ky [.reveal _, .reply _ _], rfl, rfl, fun _ _ _ x => ?_, fun p x => ?_, fun a x => ?_⟩), sx _ kg, ?_⟩
        · rw [show List.lookup _ _ = List.lookup _ t.memo from rfl, show t.memo = [] from k4] at x; cases x
        · rw [show m.used = [] from k6] at x; cases x
        · rw [show l = [] from k5] at x; cases x
        · rw [sh]
          simp only [comb, sgn, if_neg md, if_neg c]
          exact gives_turn rfl
    · refine ⟨.seen [], w, z, .inr (.inl k), by simp only [stepX, k.1]; rfl, ?_⟩
      simp only [comb, sgn, k.2.1]; rfl
    · refine ⟨.seen [], w, z, .inr (.inr k), by simp only [stepX, k.keys]; rfl, ?_⟩
      simp only [comb, sgn, k.made]; rfl
  | sign g quick ext msg rnd =>
    have none : z.1.1.tr = none → Gives h (comb E pad ρ (secret ss) (preK Nm.enc K) mskS (ss.map pattern) (Short (ss.map Fips.halves))
        (h (hpt (keyAt E ρ (secret ss)).pk)) z (.sign g quick ext msg rnd)) (.seen [], z) := fun x => by
      simp only [comb, sgn, x]
      cases g <;> rfl
    rcases k with k | k | k
    · exact ⟨_, w, z, .inl k, by simp only [stepX, step, k.1]; rfl, none k.2.2.1⟩
    · exact ⟨_, w, z, .inr (.inl k), by simp only [stepX, step, k.1]; cases g <;> rfl, none k.2.2⟩
    · cases g with
      | zero =>
        obtain ⟨a, w', z', x, y⟩ := sign_step (pad := pad) T (secret_short ss) hK k _ _ _ quick ext msg rnd
        exact ⟨a, w', z', .inr (.inr x), y⟩
      | succ g => exact ⟨.seen [], w, z, .inr (.inr k), by simp only [stepX, step, k.keys]; rfl, by simp only [comb, sgn]; rfl⟩
end MlDsa.Signer.Sd

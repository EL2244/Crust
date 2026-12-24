import MoulinMajority.Sealed.Adaptive.Keys.Quantum.Proof.Boxed
/-! # An adversary under a layer above the KEM: its counts and its law -/
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Superposed.Beside
open Classical Common Function Common.Hop Shared.Games Moulin.Proof
open MoulinMajority.Adaptive.Sealed.Keys.Superposed (kemRead)
open MoulinMajority.Adaptive.OnBytes.Superposed.Lifting
open Quantum (Tree Regs Same Live.Marked live_after)
open Common (Game Layer)
variable {G : Setup} {I Q J Q' α β γ : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool}

theorem plain_calls {a c : Q → Bool} {p : Prog Q R β} {n : ℕ} (h : Law.Plain a p n) : Law.Calls c p n := by
  induction p generalizing n with
  | ret b => trivial
  | draw d f ih => exact h.elim
  | ask x f ih => exact ⟨(Bool.toNat_le _).trans h.2.1, fun r => Law.calls_mono (ih r (h.2.2 r)) (Nat.sub_le_sub_left (Bool.toNat_le _) _)⟩
section
variable {L : Layer I R α J R' β} {a c : Q' ⊕ L.Z → Bool}
theorem mine_leaves {p : Prog Q R γ} {f : γ → Prog Q R α} {s n} (hp : Live.Marked o p) (h : L.Mine o c (p.bind f) s n) :
    Leaves (fun v => L.Mine o c (f v) s n) p := by
  induction p with
  | ret b => exact h
  | draw q k ih => exact hp.elim
  | ask x k ih => exact fun r => ih r (hp.2 r) ((if_pos hp.1).mp h r)
theorem live_mine {S : Regs} {k} (pw : Law.Pointwise o a 1 L.host) (hk : ∀ x (g : Prog _ (Two R' L.V) (R x)), Law.Plain a g 1 → Law.Calls c g k)
    {t : Tree S Q R α} {q d h ψ s n} (ht : t.Caps o (Law.Plain o · 1) q d h) (u : L.Mine o c (t.shadow ψ) s n) : (t.serve L.host L.last s).Live c ψ (n + k * h) := by
  induction t generalizing q d h ψ s n with
  | ret b => exact live_after ((Law.calls_iff.1 u).imp fun _ _ _ => trivial)
  | draw p f ih => exact fun b hb => ih b (ht b hb) (u b hb)
  | ask x f ih =>
    by_cases hx : o x
    · have h1 : 1 ≤ h := by simpa [hx] using ht.1
      have e : n + k * h = k + (n + k * (h - (o x).toNat)) := by
        obtain ⟨h', rfl⟩ := Nat.exists_eq_add_of_le' h1
        simp [hx, Nat.mul_succ]; omega
      obtain ⟨g, hg, eq⟩ := pw x s hx
      rw [e]
      refine live_after ?_
      rw [eq]
      refine Law.spends_map.2 ((Law.calls_iff.1 (hk x g hg)).imp fun r m _ => ?_)
      exact (ih r (ht.2 r) ((if_pos hx).mp u r)).mono (Nat.le_add_left ..)
    · refine live_after (Law.Spends.imp ((if_neg hx).mp u) fun r m v => ?_)
      simpa [hx] using ih r.1 (ht.2 r.1) v
  | act m op f ih => exact fun i hi => ih i (ht.2 i) (u i hi)
  | layer l f t ih =>
    have v := Quantum.Live.serve (Quantum.Live.imp (mine_leaves (Quantum.Live.marked_every fun x => Quantum.Live.of_plain (ht.1 x)) u)
      fun v hv => ih ht.2.2.2 hv) L.host s
    rw [Quantum.serve_every fun x => Quantum.stays_plain pw (ht.1 x)] at v
    exact Quantum.Live.imp (Quantum.Live.bind_iff.1 v) fun _ y => y
/-- The code of the layer. -/
abbrev codeOf (L : Layer I R α J R' β) : Quantum.Code I R α J (Two R' L.V) β := ⟨L.σ, L.first, L.host, L.last⟩
theorem through_live (A : Quantum.Attacker I Q R α) {q d h n k} (pw : Law.Pointwise o a 1 L.host)
    (hk : ∀ x (g : Prog _ (Two R' L.V) (R x)), Law.Plain a g 1 → Law.Calls c g k) (caps : A.Caps o 1 q d h) (own : L.Own o c A.shadow n) (j) :
    ((A.through L).tree j).Live c A.start (n + k * h) := live_after ((own j).imp fun y _ v => live_mine pw hk (caps.2 y.1) v)
theorem through_trimmed (A : Quantum.Attacker I Q R α) {q d h n} (b : β) (pw : Law.Pointwise o a 1 L.host) (caps : A.Caps o 1 q d h) (own : L.Own o c A.shadow n) :
    ((A.through L).trimmed c b (n + h)).Meets c (Law.Plain a · 1) q d (n + h) ∧
      ∀ j, Same ((codeOf L).run A.shadow j) (((A.through L).trimmed c b (n + h)).shadow j) := by
  have w : (A.through L).Within c (Law.Plain a · 1) q d (n + h) :=
    ⟨⟨caps.1, fun j => Quantum.caps_after_none fun y => Quantum.caps_serve _ (caps.2 y.1) (fun f s v => Quantum.plain_served pw v s) _⟩,
      fun j => (through_live A pw (fun _ _ => plain_calls) caps own j).mono (by omega)⟩
  have t := Quantum.Lift.lift.2.2.2.2.2.2.1 _ _ _ _ (A.through L) c (Law.Plain a · 1) q d (n + h) b w
  refine ⟨t.1, fun j => Quantum.Same.trans (Quantum.same_of_alike ?_) (t.2 j)⟩
  refine (congrArg (Common.Alike _) (Quantum.shadow_after (L.first j) _ A.start)).mpr ?_
  exact Common.Alike.bind_right _ fun y => Quantum.shadow_serve L.last (caps.2 y.1) (fun f v => Quantum.stays_plain pw v) _ _
end

theorem live_cut {S : Regs} {c c' : Q → Bool} (b : β) {t : Tree S Q R β} {ψ n} (u : t.Live c ψ n) (m) : (t.cut c' b m).Live c ψ n := by
  induction t generalizing ψ n m with
  | ret a => trivial
  | draw p f ih => exact fun x hx => ih x (u x hx) m
  | ask x f ih =>
    simp only [Tree.cut]
    split_ifs
    exacts [trivial, ⟨u.1, fun r => ih r (u.2 r) _⟩, ⟨u.1, fun r => ih r (u.2 r) _⟩]
  | act _ op f ih => exact fun i hi => ih i (u i hi) m
  | layer l f t ih => exact Quantum.Live.imp u fun v hv => ih hv m
/-- With all, the reads of the PRF under secrets of the KEM, and else those that may call Decaps. -/
def tally {Z : Type} (all : Bool) : RingCall G ⊕ Z → Bool | .inl (.ask ..) | .inl (.mine ..) => all | .inl (.theirs ..) => true | _ => false
theorem tally_true {Z : Type} : tally (G := G) (Z := Z) true = kemRead := by funext x; rcases x with (_ | _ | _ | _ | _) | _ <;> rfl
theorem queried_silent {Z : Type} {V : Z → Type} {p : Prog (RingCall G ⊕ Z) (Two RingCall.Reply V) β} {n} (h : Law.Plain queried p n) : Law.Calls (tally false) p 0 := by
  induction p generalizing n with
  | ret b => trivial
  | draw d f ih => exact h.elim
  | ask x f ih => rcases x with (_ | _ | _ | _ | _) | _ <;> first | exact Bool.noConfusion h.1 | exact ⟨le_rfl, fun r => ih r (h.2.2 r)⟩
theorem live_toBox {T : Regs} {S : Type} {RS : S → Type} {k : Kit G} {t : Tree T (RingCall G ⊕ S) (Two RingCall.Reply RS) Bool} {c q d m ψ n}
    (ht : t.Caps c (Law.Plain queried · 1) q d m) (u : t.Live (tally false) ψ n) (b : Book k) :
    (t.serve (Book.answer (RS := RS)) (fun a _ => pure a) b).Live opens ψ n := by
  induction t generalizing q d m ψ n b with
  | ret a => trivial
  | draw p f ih => exact fun x hx => ih x (ht x hx) (u x hx) b
  | ask x f ih =>
    have one : Law.Calls opens (Book.answer (RS := RS) x b) (tally false x).toNat := by
      rcases x with (_ | _ | _ | _ | h) | y
      exacts [⟨le_rfl, fun _ => trivial⟩, trivial, ⟨le_rfl, fun _ => trivial⟩, answer_opens (.inl (.theirs ..)) b, answer_opens (.inl (.fall h)) b, ⟨le_rfl, fun _ => trivial⟩]
    exact live_after (e := 0) (Law.spends_of_calls one u.1 fun r j l => (ih r.1 (ht.2 r.1) (u.2 r.1) r.2).mono l)
  | act _ op f ih => exact fun i hi => ih i (ht.2 i) (u i hi) b
  | layer l f t ih =>
    have v := Quantum.Live.serve (Quantum.Live.imp u fun v hv => ih ht.2.2.2 hv b) (Book.answer (RS := RS)) b
    rw [Quantum.serve_every fun x => Quantum.stays_plain answer_pointwise (ht.1 x)] at v
    exact Quantum.Live.imp (Quantum.Live.bind_iff.1 v) fun _ y => y

theorem via_self (p : Prog Q R β) : p.via (fun x => .ask x .ret) = p := by
  induction p with
  | ret b => rfl
  | draw d f ih => exact congrArg _ (funext ih)
  | ask x f ih => exact congrArg (Prog.ask x) (funext ih)
variable {U : Layer I R α (Party G → Bytes) (RingCall.Reply (G := G)) Bool}
theorem chance_through (Γ : Game (Party G → Bytes) (RingCall.Reply (G := G)) Bool) (A : I → Prog Q R α)
    {p : (Party G → Bytes) → Prog (RingCall G ⊕ U.Z) (Two RingCall.Reply U.V) Bool} (same : ∀ i, Same ((codeOf U).run A i) (p i)) :
    Quantum.Textbook.pr ((Env.random U.ν).law ((plus Γ _).run p ())) (· = true) = Γ.chance (U.run A) := by
  have e : Γ.chance (U.run A) = (Game.on Γ.ν (raise (Γ.first ())) (fun x s => raise (Γ.host x s)) fun a s => raise (Γ.last a s)).chance (U.run A) := by
    rw [Hop.chance_eq, chance_on]; rfl
  have law : (Env.random U.ν).law ((plus Γ _).run p ()) = lazy (laws U.ν Γ.ν) (play (second (raise (Γ.first ()))) (Hop.under U.V fun x s => raise (Γ.host x s))
      (fun a t => second (raise (Γ.last a t))) p) fun _ => none := by
    rw [law_random, ← via_self ((plus Γ _).run p ()), ← beside_none]
    refine (lazy_aside U.ν Γ.ν (fun z => .ask z .ret) _ _ _).trans (congrArg (lazy _ · _) ?_)
    refine (via_play (Lifting.both fun z => .ask z .ret) ((plus Γ _).first ()) (plus Γ _).host (plus Γ _).last p).trans ?_
    congr 1
    · exact Lifting.via_via ..
    · funext y s
      rcases y with x | y
      · exact Lifting.via_via ..
      · rfl
    · funext a s; exact Lifting.via_via ..
  rw [pr_true, law, ← lazy_same _ same, play_nest _ _ _ _ (codeOf U) U.first U.host U.last (fun _ _ => rfl) (fun _ _ _ => rfl) fun _ _ _ => rfl, e, comp_on, chance_on]
theorem theirs_calls (pw : Law.Pointwise o queried 1 U.host) {A : I → Prog Q R α} {n : ℕ} (u : U.Own o kemRead A n) (pk) :
    Law.Calls (· matches .theirs ..) (U.run A pk) n := by
  have h : ∀ x : RingCall G ⊕ U.Z, onBelow (fun y => !(!(y matches .theirs ..))) x → kemRead x := by rintro ((_ | _ | _ | _ | _) | z) <;> simp [kemRead]
  have pr : U.Profile o (fun y => !(y matches .theirs ..)) (max · 1) := fun x s hx => by
    obtain ⟨f, pl, e⟩ := pw x s hx
    refine ⟨f, e, fun j => ?_⟩
    rcases _root_.Adaptive.Tables.plain_one pl with ⟨c, rfl⟩ | ⟨c, g, hc, rfl⟩
    · trivial
    · rcases c with (_ | _ | _ | _ | _) | z <;> first | exact Bool.noConfusion hc | exact ⟨rfl, le_max_left .., fun _ => trivial⟩ | exact ⟨le_max_right .., fun _ => trivial⟩
  have := Pass.sends_layer (L := U) (A := A) pr (m := n) (fun i => spends_less h (u i) le_rfl fun y _ _ l v => mine_less U _ h v l) pk
  simpa only [Bool.not_not] using this
end MoulinMajority.Adaptive.OnBytes.Superposed.Beside

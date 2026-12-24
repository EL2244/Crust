import Gyre.Party.Many.Proof.DeliverEnterMore
import Gyre.Party.Many.Proof.DeliverGifts
import Gyre.Party.Many.Proof.Gifted
import Gyre.Party.Bridge.Proof.DeliverEnter
/-! # A member enters a node -/
noncomputable section
namespace Gyre.Party.Many
open Common Gyre.Circuit Gyre.Engine Classical Finset
open Gyre.Keyed (Key Digest)
open Gyre.Keyed.Typed (opens)
open Gyre.Records (Book)
open Gyre.Records.Typed (In Held Sent drive tagsOn valid numbers everyone)
open Gyre.Party.Bridge (Seed32 bitsOf bytesOf keyOf digestOf digestBytes kept Sizes events length_digestBytes)
open Gyre.Party.Drawn (Wallet)
set_option linter.unusedSectionVars false
variable [Width] {p : Setup} {κ : Fixed} {K : ℕ} {α β : Type} {gt : (x : In p (primitives p κ K)) → x.Out} {gp : Table} {z : Ring p (primitives p κ K)}
  {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {sign : Seed → Seed32} {w : World p κ K} {n : ℕ} {t : TProc p κ K} {B : TBatch p κ K}
  {v : Locks p K} {c : Committee} {sl : ℕ} {x : Member} {wl : Wallet p} {D : Finset (Party p)} {y : Shade p} {l₀ : List (Party p × Bytes)}
  {id : Identity} {req : Request} {disk₀ : List (Held p (primitives p κ K) × Vec 5 Fq)}
variable (gt gp z H E Ends sign v c sl l₀ n x wl y id req disk₀) in
def Entered (fuel : ℕ) (w : World p κ K) (t : TProc p κ K) (r : Run) (u : Pub p) (k : Plan Fq) : Prop :=
  let left := x.enter (ora κ gt gp v c sl wl sign) E Ends (some id) req r k
  ∃ o w', Gives gt gp z H E sign (enterT κ K wd H E Ends y x.last req fuel u) w o w' ∧ (w.Fits sign → o = left.1) ∧ left.1.head? ≠ some 6 ∧
    Effect gt gp Ends n x left.2 t { w with s := { w.s with disk := disk₀ } } w' ∧ ∃ y' t', Here gt gp z H E sign v c sl l₀ n left.2 wl w' y' t'
theorem gives_done {w : World p κ K} (hn : y.n = n) (out : Bytes) (u : Pub p) :
    Gives gt gp z H E sign (do setShade κ K { y with phase := .running u }; pure out) w out { w with d := { w.d with shades := w.d.shades.set n { y with phase := .running u } } } :=
  hn ▸ (Gives.setShade _).bind (.pure _)
theorem marked_cases (s : TS p κ K) (l d sid V k) : marked s l d sid V k = s.first ∨
    (marked s l d sid V k = ⟨d.job, sid, V, k, d.root, Breaks d⟩ :: s.first ∧ l = true ∧ ¬ ∃ m ∈ s.first, m.job = d.job ∧ m.sid = sid ∧ m.V = V) := by
  unfold marked; split_ifs with h; exacts [.inr ⟨rfl, h⟩, .inl rfl]
theorem enter_go (F : Facts) (on : ¬ Stopped x) {b i} (k : Plan Fq) : ∀ {fuel : ℕ} {W rest : View p} {r u w t V},
    Ready gt gp z sign w n t B v c sl x wl D r y u l₀ → Owns z id t → (req = ⟨[], []⟩ ∨ request b i r.members t.com.f = some req) → r.vote = .none →
    At H E r t B D (rest ++ W) V → (∀ l ∈ D, l ≠ t.party → (t.keys l).isSome) → Tame k →
    marks (code su H E t B ⟨D, rest ++ W, V⟩) (rest ++ W) = arrive k r.locked r.shown → (∀ e ∈ W, ∃ γ, e = .coin γ) → 64 ≤ fuel + W.length →
    W.length ≤ 60 → (k.settle.1.front.1 = 7 → k.front.1 = 7 ∧ r.locked = true) → w.s.disk = disk₀ ++ storing gt t B.sid V k →
    Entered gt gp z H E Ends sign n v c sl x wl y l₀ id req disk₀ fuel w t r u k := by
  induction k
  case lock k ih =>
    intro fuel W rest r u w t V A own hq vote P keys tame hm coins hf hW st dk
    have : arrive (.lock k) r.locked r.shown = arrive k true r.shown := by
      cases k <;> first | exact absurd rfl tame.1 | simp [arrive, Plan.settle]
    have ns : k.front.1 ≠ 7 := fun q => by simpa [Plan.front] using (st q).1
    have A' := put_same A.proc ▸ A.put (r' := { r with locked := true }) (t' := t) ⟨rfl, rfl, rfl, rfl⟩ A.view (u' := u)
    exact ih A' own hq vote ⟨P.1, P.2, P.3, P.4⟩ keys tame.2 (hm.trans this) coins hf hW
      (fun q => by cases k <;> first | exact absurd rfl tame.1 | exact absurd q ns) (by cases k <;> first | exact absurd rfl ns | exact dk)
  all_goals
    intro fuel W rest r u w t V A own hq vote P keys tame hm coins hf hW st dk
    obtain ⟨fuel, rfl⟩ : ∃ m, fuel = m + 1 := ⟨fuel - 1, by omega⟩
    obtain rfl : y.n = n := A.who.1
    have go : Going w y.n t B ⟨D, rest ++ W, V⟩ := ⟨⟨A.proc, A.dealt.batch⟩, P.live, P.seen⟩
    simp only [arrive, Plan.settle, Bool.or_false] at hm
    obtain ⟨c₁, pl, hr⟩ := place_marks (H := H) (E := E) A.dealt.batch P.seen
    have op := opens_marks (H := H) (E := E) (t := t) (B := B) ⟨D, rest ++ W, V⟩ (rest ++ W)
    have neat := neat_at (H := H) (E := E) (B := B) A.base ⟨D, rest ++ W, V⟩ (rest ++ W)
    simp only [hm] at pl hr op neat
    have sk := skeleton_spec (H := H) (E := E) (u := { u with events := rest ++ W, view := digestBytes V, halted := t.halted }) A.base A.dealt
      ⟨A.who.2.2.2.1, A.batch.1, A.who.2.2.2.2.2.2.1, A.who.2.2.2.2.2.2.2.1⟩ (A.pub.1.trans A.holds.members.1) P.live P.seen
    have rf := Gives.refresh (gt := gt) (gp := gp) (z := z) (H := H) (E := E) (sign := sign) (u := u) A.who.1 A.proc
    simp only [P.seen, Option.elim_some] at rf
    obtain ⟨u₁, u₂, u₃, u₄, u₅, u₆, u₇⟩ := A.pub
    unfold Entered enterT
    rw [pl] at sk
    generalize hsk : skeleton H E y _ = sk' at sk
    simp only [P.live] at hsk
    obtain ⟨c', l'⟩ := sk'
    obtain ⟨sk, rfl⟩ : _ ∧ l' = r.locked := sk
    cases c₁ <;> simp only [relay, reduceCtorEq, Plan.sum.injEq, Plan.show.injEq, Plan.tell.injEq, Plan.store.injEq] at hr
    cases c' <;> simp only [Plan.map, reduceCtorEq, Plan.sum.injEq, Plan.show.injEq, Plan.tell.injEq, Plan.store.injEq] at sk
    simp only [storing, List.append_nil] at dk
    have start {f : Pub p × Bool → Tr p κ K Bytes} {a w'} := fun h : Gives gt gp z H E sign (f _) w a w' => rf.bind h
  case coin k ih _ _ =>
    have g := gives_coin (gt := gt) (gp := gp) (z := z) (sign := sign) go pl
    have eγ : (ora κ gt gp v c sl wl sign).challenge r.view = gt (.coin V) := by rw [P.view]; exact seen_challenge _
    have ev : (ora κ gt gp v c sl wl sign).view r.view 14 (pack (List.ofFn (gt (.coin V)))) = digestBytes (gt (.hash (.next V (.coin (gt (.coin V)))))) := by
      rw [P.view]; exact seen_next V rfl (by simp [pack_length, packedLen])
    have short := (neat_at (H := H) (E := E) (B := B) A.base ⟨D, rest ++ W, V⟩ rest).2.2.2.2.1 W coins (by rw [hm]; rfl)
    have ns : (advance (.coin k, r.locked, shownAt (.coin k) r.locked r.shown) (.coin (gt (.coin V)) : Event p)).1.front.1 ≠ 7 := fun q => by
      simpa using (neat.2.2.1 (.coin (gt (.coin V))) q).1
    obtain ⟨o, w', g', q₀, q₁, q₂, q₃⟩ := ih (gt (.coin V)) (fuel := fuel) (W := W ++ [.coin (gt (.coin V))]) (rest := rest)
      (A.put (r' := { r with view := digestBytes (gt (.hash (.next V (.coin (gt (.coin V)))))) }) (t' := after gt t ⟨D, rest ++ W, V⟩ (.coin (gt (.coin V))))
        ⟨rfl, rfl, rfl, rfl⟩ (length_digestBytes _)
        (u' := { u with events := rest ++ W, view := digestBytes V, halted := false, locked := r.locked }))
      own hq vote ⟨P.live, by rw [← List.append_assoc]; rfl, rfl, P.tame⟩ keys (tame _)
      (by rw [← List.append_assoc, marks_append]; erw [hm]; rfl)
      (fun e he => (List.mem_append.1 he).elim (coins e) fun q => ⟨_, List.mem_singleton.1 q⟩) (by simp; omega) (by simp; omega)
      (fun q => (ns q).elim) (by
        refine dk.trans ((List.append_nil _).symm.trans (congrArg _ ?_))
        generalize hk : k (gt (.coin V)) = k' at ns
        cases k' <;> first | rfl | exact (ns (by simp [advance, arrive, Plan.pre, hk, Plan.settle, Plan.front])).elim)
    refine ⟨o, w', start ?_, ?_⟩
    · simp only [hsk, P.live, Bool.false_eq_true, if_false]
      refine g.bind ?_
      exact g'
    · simp only [Member.enter, eγ, ev]; exact ⟨q₀, q₁, q₂.put, q₃⟩
  all_goals
    have lv : ∀ {r' : Run} {t' : TProc p κ K} {x' : Member} {rest' V'}, r'.members = r.members → r'.got = r.got → t'.party = t.party ∧ t'.duty = t.duty → t'.keys = t.keys →
        (∀ a, a ∈ x'.stated ∨ a ∈ x'.earlier → ∃ e ∈ t'.said, a = digestBytes e) → r'.vote = r.vote → At H E r' t' B D rest' V' →
        (let y := marks (code su H E t' B ⟨D, rest', V'⟩) rest'; r'.plan = kept y.1 ∧ r'.locked = y.2.1 ∧ r'.shown = y.2.2 ∧
          (r'.plan.front.1 = 2 → gt (.hash (.statement (Member.echoKind r') B.sid V' 0)) ∈ t'.said) ∧
          ∀ v note k, r'.plan = .show v note k → gt (.hash (.statement (Member.showKind r') B.sid V' (gt (.hash (.body v))))) ∈ t'.said) →
        Live gt H E x' r' t' B D := fun a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ =>
      ⟨⟨by rw [Records.Typed.Proc.com, a₁, a₃.1, a₃.2]; exact A.holds.members,
        by rw [Records.Typed.Proc.com, a₁, a₂, a₃.1, a₃.2, a₄]; exact A.holds.got⟩, a₅, fun q => absurd (a₆.trans vote) q,
        by rw [a₇.view]; simp, .inr (.inl ⟨_, _, a₇, a₆.trans vote, by rw [a₃.1, a₄]; exact keys, a₈⟩)⟩
    have nv : ∀ {r' : Run}, r'.vote = r.vote → ∀ r'', Phase.running r' = .running r'' → r''.vote ≠ .disclosed := fun q _ e => by
      cases e; rw [q, vote]; simp
    have said : ∀ e a, a ∈ some (digestBytes e) ∨ a ∈ x.stated → ∃ e' ∈ e :: t.said, a = digestBytes e' := fun e a q =>
      q.elim (fun q => ⟨e, List.mem_cons_self, (Option.some.inj q).symm⟩) fun q => (A.said a (.inl q)).imp fun _ q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
    have plain : ∀ (out : Bytes) k, kept (marks (code su H E t B ⟨D, rest ++ W, V⟩) (rest ++ W)).1 = k → k.front.1 ≠ 2 → k.front.1 ≠ 3 → out.head? ≠ some 6 → w.s.disk = disk₀ →
        (marks (code su H E t B ⟨D, rest ++ W, V⟩) (rest ++ W)).2 = (r.locked, r.shown) → ∀ m,
        Gives gt gp z H E sign m w out { w with d := { w.d with shades := w.d.shades.set y.n { y with phase := .running { u with
          events := rest ++ W, view := digestBytes V, halted := false, locked := r.locked } } } } →
        ∃ o w', Gives gt gp z H E sign m w o w' ∧ (w.Fits sign → o = out) ∧ out.head? ≠ some 6 ∧
          Effect gt gp Ends y.n x (x.at' { r with plan := k }) t { w with s := { w.s with disk := disk₀ } } w' ∧
          ∃ y' t', Here gt gp z H E sign v c sl l₀ y.n (x.at' { r with plan := k }) wl w' y' t' := fun out k hk k₂ k₃ ho hd hm' m g => by
      subst hd
      refine ⟨_, w.ends y.n { y with phase := .running { u with
          events := rest ++ W, view := digestBytes V, halted := false, locked := r.locked } } t w.s.first,
        by simp only [World.ends, Records.Typed.set_same A.proc]; exact g, fun _ => rfl, ho,
        effect_ends (fun _ q => q) (nv rfl) (.inl rfl), _, _, A.ends (r' := { r with plan := k }) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          (lv rfl rfl ⟨rfl, rfl⟩ rfl A.said rfl ⟨P.1, P.2, P.3, P.4⟩ ⟨hk.symm, (congrArg Prod.fst hm').symm, (congrArg Prod.snd hm').symm,
            fun q => absurd q k₂, fun _ _ _ q => absurd (by rw [show k = _ from q]; rfl) k₃⟩)
          ⟨u₁, rfl, u₂, u₃, u₄, u₅, P.live.symm, u₆, u₇, fun _ => ⟨P.view.symm, fun V' q => by rw [P.seen] at q; cases q; rfl,
            fun _ _ _ q => absurd (by rw [show k = _ from q]; rfl) k₃⟩⟩⟩
  case stop =>
    refine plain _ .stop (by rw [hm]; rfl) (by simp [Plan.front]) (by simp [Plan.front]) (by simp only [Member.enter]; split_ifs <;> simp) dk (by rw [hm]; rfl) _ (start ?_)
    simp only [hsk, P.live, Bool.false_eq_true, if_false]
    exact gives_done rfl _ _
  case ask k _ _ _ =>
    refine plain _ (.ask k) (by rw [hm]; rfl) (by simp [Plan.front]) (by simp [Plan.front]) (by simp [Member.enter]) dk (by rw [hm]; rfl) _ (start ?_)
    simp only [hsk, P.live, Bool.false_eq_true, if_false]
    exact gives_done rfl _ _
  case sum _ k _ a k₁ a' _ =>
    obtain ⟨rfl, -⟩ := hr
    have len : a'.length = a.length := by simpa using congrArg List.length sk.1
    obtain ⟨o, g, eo⟩ := F.parts p κ K gt gp z H E sign w y.n t B v c sl x wl r D _ V a k₁ _ req b i y A.toSetting go P.view A.batch.1
      A.who.2.2.2.2.2.2.1 pl (neat.1 nofun) hq
    refine plain _ (.sum a k) (by rw [hm]; rfl) (by simp [Plan.front]) (by simp [Plan.front])
      (by simp only [Member.enter, Member.answerParts, Member.parts]; split_ifs <;> simp) dk (by rw [hm]; rfl) _ (start ?_)
    simp only [hsk, P.live, Bool.false_eq_true, if_false, Member.enter, Member.answerParts, len]
    cases x.last
    · exact gives_done rfl _ _
    · refine g.bind ?_
      simp only [if_true]
      rw [← eo, ← A.who.2.1, ← u₁, ← A.dealt.size.1, ← A.batch.1]; exact gives_done rfl _ _
  case echo k _ _ _ =>
    subst dk
    have k7 : Member.echoKind r ≠ 7 := by unfold Member.echoKind; split_ifs <;> omega
    obtain ⟨e, he⟩ : ∃ e, e = gt (.hash (.statement (Member.echoKind r) B.sid V 0)) := ⟨_, rfl⟩
    let u' : Pub p := { u with events := rest ++ W, view := digestBytes V, halted := false, locked := r.locked }
    obtain ⟨e₁, e₂, g⟩ := gives_tagged (H := H) (E := E) F A (u' := u') (r' := { r with plan := .echo k }) (w' := w.put y.n (say t e)) rfl rfl ⟨u₁, P.view.symm⟩ ⟨rfl, rfl⟩
      (kind := Member.echoKind r) (V := V) (a := 0) (e := e) (by unfold Member.echoKind; split_ifs <;> omega) (fun _ => P.view) (by rw [if_neg k7, he])
      (f := fun s τ => do
        setShade κ K { y with phase := .running { u' with
          stated := some s, earlier := u'.stated, text := statementText y u' (Member.echoKind r) (digestBytes 0), earlierText := u'.text } }
        pure (4 :: τ)) (gives_done rfl _ _)
    simp only [Member.enter, Member.echo, ← digestBytes_zero]
    refine ⟨_, w.ends y.n { y with phase := .running { u' with
        stated := some (digestBytes e), earlier := u'.stated, text := statementText y u' (Member.echoKind r) (digestBytes 0), earlierText := u'.text } }
      (say t e) w.s.first, start ?_, fun _ => rfl, by simp, effect_ends (fun _ q => q) (nv rfl) (.inl rfl), _, _,
      A.ends (r' := { r with plan := .echo k }) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        (lv rfl rfl ⟨rfl, rfl⟩ rfl (fun a q => said e a (e₁ ▸ q)) rfl ⟨P.1, P.2, P.3, P.4⟩ ⟨by erw [hm]; rfl, by erw [hm], by erw [hm]; rfl,
          fun _ => he ▸ List.mem_cons_self, fun _ _ _ q => by cases q⟩)
        ⟨u₁, rfl, u₂, u₃, congrArg some e₁.symm, u₄, P.live.symm, fun a q => ⟨(Option.some.inj q).symm.trans e₂.symm, length_text A (by simp [u']) _ _⟩, u₆,
          fun _ => ⟨P.view.symm, fun V' q => by rw [show (say t e).seen = _ from P.seen] at q; cases q; rfl, fun _ _ _ q => by cases q⟩⟩⟩
    simp only [hsk, P.live, Bool.false_eq_true, if_false, ← digestBytes_zero]
    exact (gives_vouch go pl he).bind g
  case «show» _ _ k _ a note _ a' note' _ =>
    subst dk
    obtain ⟨rfl, rfl, -⟩ := hr
    obtain rfl : note' = note := sk.2.1
    let r' : Run := { r with plan := .show a note' k, shown := if ¬ r.locked then 0 else if note' = [] then r.shown + 1 else 1 }
    have sh : shownAt (.show a note' k) r.locked r.shown = r'.shown := by simp only [shownAt, Plan.front, if_true, r']; exact if_congr Iff.rfl rfl (if_congr Iff.rfl rfl rfl)
    rw [sh] at op neat hm
    have k7 : Member.showKind r' ≠ 7 ∧ Member.showKind r' < 256 := by have := neat.2.1; unfold Member.showKind; split_ifs <;> omega
    obtain ⟨e, he⟩ : ∃ e, e = gt (.hash (.statement (Member.showKind r') B.sid V (gt (.hash (.body a))))) := ⟨_, rfl⟩
    have eb : (ora κ gt gp v c sl wl sign).digest 19 (pack a) = digestBytes (gt (.hash (.body a))) := seen_body (neat.1 nofun)
    let u' : Pub p := { u with events := rest ++ W, view := digestBytes V, halted := false, locked := r.locked, shown := r'.shown }
    obtain ⟨e₁, e₂, g⟩ := gives_tagged (H := H) (E := E) F A (u' := u') (r' := r')
      (w' := { w with s := { (w.put y.n (say t e)).s with first := marked w.s r.locked t.duty B.sid V note'.length } }) rfl rfl ⟨u₁, P.view.symm⟩ ⟨rfl, rfl⟩
      (kind := Member.showKind r') (V := V) (a := gt (.hash (.body a))) (e := e) k7.2 (fun _ => P.view) (by rw [if_neg k7.1, he])
      (f := fun s τ => do
        setShade κ K { y with phase := .running { u' with
          stated := some s, earlier := u'.stated, own := a
          text := statementText y u' (Member.showKind r') (digestBytes (gt (.hash (.body a)))), earlierText := u'.text } }
        pure (5 :: pack a ++ τ)) (gives_done rfl _ _)
    simp only [Member.enter, eb]
    refine ⟨_, w.ends y.n { y with phase := .running { u' with
        stated := some (digestBytes e), earlier := u'.stated, own := a
        text := statementText y u' (Member.showKind r') (digestBytes (gt (.hash (.body a)))), earlierText := u'.text } }
      (say t e) (marked w.s r.locked t.duty B.sid V note'.length), start ?_, fun _ => rfl, by simp,
      effect_ends (fun _ q => by split_ifs; exacts [List.mem_cons_of_mem _ q, q]) (nv rfl) ((marked_cases ..).imp (fun q => q) fun q =>
        ⟨_, _, _, q.1, A.dealt.sid, by rw [if_neg (neat.2.2.2.2.2 rfl), if_pos q.2.1, P.view]; exact List.mem_cons_self, q.2.2⟩), _, _,
      A.ends (r' := r') ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        (lv rfl rfl ⟨rfl, rfl⟩ rfl (fun a q => said e a (e₁ ▸ q)) rfl ⟨P.1, P.2, P.3, P.4⟩ ⟨by erw [hm]; rfl, by erw [hm], by erw [hm],
          fun q => (by cases q), fun _ _ _ q => by cases q; exact he ▸ List.mem_cons_self⟩)
        ⟨u₁, rfl, rfl, u₃, congrArg some e₁.symm, u₄, P.live.symm, fun a q => ⟨(Option.some.inj q).symm.trans e₂.symm, length_text A (by simp [u']) _ _⟩, u₆,
          fun _ => ⟨P.view.symm, fun V' q => by rw [show (say t e).seen = _ from P.seen] at q; cases q; rfl, fun _ _ _ q => by cases q; rfl⟩⟩⟩
    simp only [u₂] at hsk
    simp only [hsk, P.live, Bool.false_eq_true, if_false, u₂]
    refine (gives_show go pl (he.trans (by rw [op]; rfl))).bind ?_
    refine (Gives.dig 19 (pack a)).bind ?_
    erw [eb]; exact g
  case tell _ k _ a k₁ a' _ =>
    subst dk
    obtain ⟨rfl, hr⟩ := hr
    have lk : r.locked = true := neat.2.2.2.1 rfl
    have hn := (List.getElem?_eq_some_iff.1 A.proc).1
    have ky : y.task.kind = x.task.kind := congrArg _ A.who.2.2.2.1
    by_cases kind : x.task.kind = .reshare
    · obtain ⟨nm, _, job⟩ := A.base.moves.1 kind
      obtain ⟨c', ht⟩ := Option.isSome_iff_exists.1 (A.base.target.2 kind)
      have run : (t.plan su H E B ⟨D, rest ++ W, V⟩).run (rest ++ W) = (.tell a k₁, r.locked) := by
        simpa only [Records.Typed.place, A.dealt.batch, P.seen] using pl
      obtain ⟨rfl, -, rfl⟩ := reshare_tell job run
      obtain rfl : Plan.stop = k := hr
      obtain ⟨e, he⟩ : ∃ e, e = gt (.hash (.statement (if r.locked then 3 + opens (t.plan su H E B ⟨D, rest ++ W, V⟩) (rest ++ W) else 2) B.sid V
        (gt (.hash (.body []))))) := ⟨_, rfl⟩
      obtain ⟨q, hq⟩ : ∃ q, q = parcelsOf gt t (fun ek => (primitives p κ K).wrap ek (bitsOf (nth v.coins sl fun k => ((seen κ gt gp).digest 9 ek).getD k.val 0)))
        B.sid V (Reshare.gifts t.duty.next.com t.s1 (Reshare.tape t.com D t.points)) := ⟨_, rfl⟩
      obtain ⟨e₂, len, e₃⟩ := give_eq (id := id) (r := r) (sign := sign) A.base A.dealt ht (fun _ ok => ora_link A.sizes ok _) P.view hq
      have g := gives_gifts (gp := gp) (sign := sign) go job A.base.me.2.1 pl (fun ek => A.ground.link A.base A.slot ek _) he hq rfl
      rw [← A.who.2.2.2.2.1, ← A.batch.1] at e₂ len
      generalize gt (.hash (.given t.duty.task B.sid V (digestsOf gt t q))) = d at e₂ e₃ g
      generalize htext : y.name ++ y.batch.sid ++ digestBytes V ++ ((digestsOf gt t q).map digestBytes).flatten = text at e₂ len
      simp only [Member.enter, kind, if_true, Option.elim_some, laid, job, e₃]
      refine ⟨8 :: ((digestsOf gt t q).map digestBytes).flatten ++ signWith z w.R w.b t.party (enc (.given, d)) ++
          (everyone t.duty.next.com).flatMap fun j => (q j).elim [] (giftBytes κ K),
        { w with
          d := { w.d with
            signed := (byte 22 :: text, (seen κ gt gp).digest 22 text) :: w.d.signed
            twin := w.d.twin || decide (∃ e ∈ w.d.signed, e.1 ≠ byte 22 :: text ∧ e.2 = (seen κ gt gp).digest 22 text)
            shades := w.d.shades.set y.n { y with phase := .running { u with
              events := rest ++ W ++ [.told], view := digestBytes V, halted := false, locked := r.locked } } }
          s := { w.s with procs := w.s.procs.set y.n (after gt (say t e) ⟨D, rest ++ W, V⟩ .told), first := marked w.s r.locked t.duty B.sid V 0 }
          b := { w.b with signed := (t.party, enc (.given, d)) :: w.b.signed } }, start ?_, fun fit => by rw [sign_eq own fit w.b], by simp,
        ⟨⟨rfl, rfl, rfl, fun q => by simp [show w.d.twin = true from q], _, rfl⟩, ⟨rfl, rfl, _, rfl, rfl⟩, rfl, ⟨rfl, rfl, rfl, rfl, rfl, fun _ q => q⟩,
          (marked_cases ..).imp (fun q => q) fun q => ⟨_, _, _, q.1, A.dealt.sid, by
            rw [if_pos kind]; exact ⟨rfl, List.ne_nil_of_mem (mem_gifted.2 ⟨_, rfl, ⟨kind, lk, rfl⟩, rfl⟩)⟩, q.2.2⟩, .inl ⟨rfl, rfl, rfl⟩,
          .inl ⟨rfl, fun r' e q => absurd q (nv (r' := { r with plan := .stop }) rfl r' e)⟩⟩,
        _, after gt (say t e) ⟨D, rest ++ W, V⟩ .told, A.ground, A.slot, List.getElem?_set_self A.room, List.getElem?_set_self hn,
        A.base.congr (by exact ⟨rfl, rfl, rfl, rfl, rfl⟩) (by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) A.base.approved,
        ⟨B, D, A.dealt.congr, ⟨A.holds.members, A.holds.got⟩, fun a q => (A.said a q).imp fun _ q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩,
          fun q => absurd vote q, A.view, .inr (.inr ⟨P.live, ⟨_, _, rfl⟩, vote, rfl, lk, ?_⟩)⟩,
        ⟨A.who, A.same, A.batch.1, A.batch.2, _, rfl, u₁, rfl, u₂, u₃, u₄, u₅, P.live.symm, u₆, u₇,
          fun _ => ⟨P.view.symm, fun V' q => by cases q; rfl, fun _ _ _ q => by cases q⟩⟩,
        fun e he => ?_, nodup_noted A.apart fun e he q => ?_, ?_⟩
      · simp only [hsk, P.live, Bool.false_eq_true, if_false]
        refine g.bind ((Gives.refresh (t := after gt (say t e) ⟨D, rest ++ W, V⟩ .told) A.who.1 (List.getElem?_set_self hn)).bind ?_)
        simp only [after, say, Option.elim_some, P.live, ky, kind, ne_eq, not_true, if_false, htext]
        refine (Gives.noteSig 22 text len).bind ?_
        rw [← A.who.2.2.2.2.2.2.2.1]
        exact gives_done rfl _ _
      · simp only [Records.Typed.place, after, say, A.dealt.batch]
        erw [Plan.run_snoc, run, lk]; rfl
      · rcases List.mem_cons.1 he with rfl | he
        exacts [⟨rfl, .inr (.inr ⟨.inr rfl, lk, rfl⟩)⟩, ⟨(A.past e he).1, (A.past e he).2.imp (fun q => q) .inl⟩]
      · rcases (A.past e he).2 with k | k <;> rw [q] at k <;> cases k
      · obtain ⟨l, q₁, q₂⟩ := A.log
        exact ⟨_ :: l, congrArg _ q₁, by rw [List.map_cons, drop_enc, ← e₂]; exact q₂.cons _⟩
    have job : ∀ a n, t.duty.job ≠ .reshare a n := fun a n q => kind (A.base.moves.2 ⟨a, n, q⟩)
    rw [laid_plain job] at *
    obtain ⟨e, he⟩ : ∃ e, e = gt (.hash (.statement (if r.locked then 3 + opens (t.plan su H E B ⟨D, rest ++ W, V⟩) (rest ++ W) else 2) B.sid V
      (gt (.hash (.body a))))) := ⟨_, rfl⟩
    have ev : (ora κ gt gp v c sl wl sign).view r.view 15 [] = digestBytes (gt (.hash (.next V .told))) := by
      rw [P.view]; exact seen_next V rfl (by simp)
    have hk : marks (code su H E t B ⟨D, rest ++ W, V⟩) (rest ++ W ++ [.told]) = (k, r.locked, r.shown) ∧ kept k = k ∧ k.front.1 ≠ 2 ∧ k.front.1 ≠ 3 := by
      rw [marks_append, hm]
      have := tame.1
      cases k <;> simp [Plan.front] at this <;> simp [advance, arrive, Plan.pre, Plan.settle, shownAt, Plan.front, kept]
    simp only [Member.enter, kind, if_false, ev]
    refine ⟨_, w.ends y.n { y with phase := .running { u with
        events := rest ++ W ++ [.told], view := digestBytes (gt (.hash (.next V .told))), halted := false, locked := r.locked } }
      (after gt (say t e) ⟨D, rest ++ W, V⟩ .told) (marked w.s r.locked t.duty B.sid V 0), start ?_, fun _ => rfl, by simp,
      effect_ends (fun _ q => List.mem_cons_of_mem _ q) (nv rfl) ((marked_cases ..).imp (fun q => q) fun q =>
        ⟨_, _, _, q.1, A.dealt.sid, by rw [if_neg kind, P.view]; exact List.mem_cons_self, q.2.2⟩), _, _,
      A.ends (r' := { r with plan := k, view := digestBytes (gt (.hash (.next V .told))) }) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        (lv rfl rfl ⟨rfl, rfl⟩ rfl (fun a q => (A.said a q).imp fun _ q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩) rfl ⟨P.1, rfl, rfl, P.4⟩
          ⟨by erw [hk.1]; exact hk.2.1.symm, by erw [hk.1], by erw [hk.1], fun q => absurd q hk.2.2.1,
            fun _ _ _ q => absurd (by rw [show k = _ from q]; rfl) hk.2.2.2⟩)
        ⟨u₁, rfl, u₂, u₃, u₄, u₅, P.live.symm, u₆, u₇, fun _ => ⟨rfl, fun V' q => by cases q; rfl,
          fun _ _ _ q => absurd (by rw [show k = _ from q]; rfl) hk.2.2.2⟩⟩⟩
    simp only [hsk, P.live, Bool.false_eq_true, if_false]
    refine (gives_tell go job pl he).bind ((Gives.refresh (t := after gt (say t e) ⟨D, rest ++ W, V⟩ .told) A.who.1 (List.getElem?_set_self hn)).bind ?_)
    simp only [after, say, Option.elim_some, P.live, ky, kind, ne_eq, not_false_eq_true, if_true]
    exact gives_done rfl _ _
  case store _ _ _ rho tt s1 rho' tt' s1' =>
    obtain ⟨rfl, rfl, rfl⟩ := hr
    obtain ⟨rfl, rfl⟩ : rho' = rho ∧ tt' = tt := ⟨sk.1, sk.2.1⟩
    have lk : r.locked = true := (st rfl).2
    have ek := seen_key (gt := gt) (gp := gp) rho' tt'
    obtain ⟨a, ha⟩ : ∃ a, a = gt (.hash (.name B.sid V (gt (.hash (.key rho' tt'))))) := ⟨_, rfl⟩
    have en : (seen κ gt gp).digest 5 (y.batch.sid ++ digestBytes V ++ keyName (seen κ gt gp) rho' tt') = digestBytes a := by
      rw [A.batch.1, A.dealt.sid, ha]; exact seen_name B.sid V rho' tt'
    have em : made (ora κ gt gp v c sl wl sign) x.batch.sid r.view rho' tt' = ⟨rho', tt', digestBytes a⟩ := by
      rw [← en, A.batch.1, P.view]; rfl
    have g₁ := Gives.noteKept (gt := gt) (gp := gp) (z := z) (H := H) (E := E) (sign := sign) (w := w) 4 (List.ofFn rho' ++ pack (List.ofFn tt'))
      (by simp only [List.length_append, List.length_ofFn, pack_length, packedLen]; norm_num)
    have l5 : (y.batch.sid ++ digestBytes V).length = 128 := by simp [A.batch.1, A.dealt.sid]
    have g₂ := fun w => Gives.noteKept (gt := gt) (gp := gp) (z := z) (H := H) (E := E) (sign := sign) (w := w) 5
      (y.batch.sid ++ digestBytes V ++ keyName (seen κ gt gp) rho' tt') (by rw [List.length_append, l5, ek]; simp)
    simp only [en] at g₂
    generalize hk₄ : byte 4 :: (List.ofFn rho' ++ pack (List.ofFn tt')) = t₄ at g₁
    generalize hk₅ : byte 5 :: (y.batch.sid ++ digestBytes V ++ keyName (seen κ gt gp) rho' tt') = t₅ at g₂
    obtain ⟨tw, htw, g⟩ : ∃ tw, ((w.d.twin → tw = true) ∧ (tw = false → ∀ e ∈ (t₅, digestBytes a) :: (t₄, keyName (seen κ gt gp) rho' tt') :: w.d.kept, ∀ e' ∈ (t₅, digestBytes a) :: (t₄, keyName (seen κ gt gp) rho' tt') :: w.d.kept, e.2 = e'.2 → e.1 = e'.1 ∨ (e ∈ w.d.kept ∧ e' ∈ w.d.kept))) ∧ ∀ {f : Bytes → Tr p κ K Bytes} {o w'},
        Gives gt gp z H E sign (f (digestBytes a)) { w with d := { w.d with
          kept := (t₅, digestBytes a) :: (t₄, keyName (seen κ gt gp) rho' tt') :: w.d.kept, twin := tw } } o w' →
        Gives gt gp z H E sign (do f (← noteKept κ K wd 5 (y.batch.sid ++ digestBytes V ++
          (← noteKept κ K wd 4 (List.ofFn rho' ++ pack (List.ofFn tt')))))) w o w' := by
      refine ⟨_, ⟨fun q => ?_, fun q => ?_⟩, fun h => g₁.bind ((g₂ _).bind h)⟩
      · rw [q]; rfl
      · exact Bridge.kept_apart q
    subst hk₄ hk₅
    have live : ∀ so, Live gt H E { x.at' { r with plan := .stop } with stored := so } { r with plan := .stop } t B D := fun _ =>
      lv rfl rfl ⟨rfl, rfl⟩ rfl A.said rfl ⟨P.1, P.2, P.3, P.4⟩ ⟨by rw [hm]; rfl, by rw [hm], by rw [hm]; rfl, fun q => (by cases q), fun _ _ _ q => (by cases q)⟩
    have sd : ∀ {so so'} {fit : Prop}, (so'.map fun a : Bytes × Rho × Vec 6 Fq × Bytes => (a.1, a.2.1, a.2.2.1)) =
          (so.map fun a : Share × Bytes => (a.1.sharing.name, a.1.sharing.rho, a.1.sharing.t)) → (fit → so'.map (·.2.2.2) = so.map (·.2)) →
        Shaded gt gp fit y.n { x.at' { r with plan := .stop } with stored := so } wl { y with
          phase := .running { u with events := rest ++ W, view := digestBytes V, halted := false, locked := r.locked }, stored := so' } t :=
      fun q₁ q₂ => ⟨A.who, ⟨A.same.1, A.same.2.1, q₁, q₂⟩, A.batch.1, A.batch.2, _, rfl, u₁, rfl, u₂, u₃, u₄, u₅, P.live.symm, u₆, u₇,
        fun _ => ⟨P.view.symm, fun V' q => by rw [P.seen] at q; cases q; rfl, fun _ _ _ q => (by cases q)⟩⟩
    have hset := Records.Typed.set_same A.proc
    simp only [Member.enter, em]
    by_cases en' : Ends rho'
    swap
    · refine ⟨_, { w with d := { w.d with
          kept := (byte 5 :: (y.batch.sid ++ digestBytes V ++ keyName (seen κ gt gp) rho' tt'), digestBytes a) ::
            (byte 4 :: (List.ofFn rho' ++ pack (List.ofFn tt')), keyName (seen κ gt gp) rho' tt') :: w.d.kept
          twin := tw, shades := w.d.shades.set y.n { y with phase := .running { u with events := rest ++ W, view := digestBytes V, halted := false, locked := r.locked } } } }, start (by simp only [hsk, P.live, Bool.false_eq_true, if_false, en', not_false_eq_true, if_true]; exact g (gives_done rfl _ _)), fun _ => rfl, by simp,
        ⟨⟨rfl, rfl, rfl, htw.1, _, rfl⟩, ⟨rfl, rfl, t, hset.symm, rfl⟩, rfl, ⟨rfl, rfl, rfl, rfl, rfl, fun _ q => q⟩, .inl rfl,
          .inr ⟨a, rho', tt', s1, _, ha ▸ dk, on, rfl, l5, htw.2, by simp only [en', if_false]⟩, .inl ⟨rfl, fun r' e q => absurd q (nv (r' := { r with plan := .stop }) rfl r' e)⟩⟩, _, t,
        A.ground, A.slot, List.getElem?_set_self A.room, A.proc, A.base.congr (by exact ⟨rfl, rfl, rfl, rfl, rfl⟩) (by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
          A.base.approved, ⟨B, D, A.dealt.congr, live _⟩, by simp only [en', if_false]; exact sd A.same.2.2.1 A.same.2.2.2,
        fun e he => ⟨(A.past e he).1, (A.past e he).2.imp (fun q => q) .inl⟩, fun q => A.apart (by by_contra k; simp [htw.1 (by simpa using k)] at q), A.log⟩
    obtain ⟨text, htext⟩ : ∃ text, text = y.name ++ (PK.of (rho', E rho') tt').encode ++ digestBytes a := ⟨_, rfl⟩
    have lt : text.length + 1 < 2 ^ 64 := by rw [htext, A.who.2.2.2.2.1]; simp [PK.length_encode]
    have l64 : ((seen κ gt gp).digest 6 text).length = 64 := List.length_ofFn
    have ex : x.task.name (ora κ gt gp v c sl wl sign) ++ (PK.of (rho', E rho') tt').encode ++ digestBytes a = text := by
      rw [htext, A.who.2.2.2.2.1, ← A.base.name.1]; rfl
    refine ⟨_, { w with
        d := { w.d with
          kept := (byte 5 :: (y.batch.sid ++ digestBytes V ++ keyName (seen κ gt gp) rho' tt'), digestBytes a) ::
            (byte 4 :: (List.ofFn rho' ++ pack (List.ofFn tt')), keyName (seen κ gt gp) rho' tt') :: w.d.kept
          twin := tw || decide (∃ e ∈ w.d.signed, e.1 ≠ byte 6 :: text ∧ e.2 = (seen κ gt gp).digest 6 text)
          signed := (byte 6 :: text, (seen κ gt gp).digest 6 text) :: w.d.signed
          shades := w.d.shades.set y.n { y with
            phase := .running { u with events := rest ++ W, view := digestBytes V, halted := false, locked := r.locked }
            stored := some (digestBytes a, rho', tt', 7 :: signWith z w.R w.b y.party (enc (.certificate, digestOf ((seen κ gt gp).digest 6 text)))) } }
        b := { w.b with signed := (y.party, enc (.certificate, digestOf ((seen κ gt gp).digest 6 text))) :: w.b.signed } }, start (by
        simp only [hsk, P.live, Bool.false_eq_true, if_false, en', not_true]
        refine g ?_
        rw [← htext]
        refine (Gives.noteSig 6 text lt).bind ((gives_certify (A.who.2.2.1 ▸ A.base.me.2.1) _).bind ?_)
        exact (Gives.setShade _).bind (.pure _)), fun _ => rfl, by simp,
      ⟨⟨rfl, rfl, rfl, fun q => by simp [htw.1 q], _, rfl⟩, ⟨rfl, rfl, t, hset.symm, rfl⟩, rfl, ⟨rfl, rfl, rfl, rfl, rfl, fun _ q => q⟩, .inl rfl,
        .inr ⟨a, rho', tt', s1, _, ha ▸ dk, on, rfl, l5, fun q => htw.2 (Bool.or_eq_false_iff.1 q).1, by
          simp only [en', if_true, A.base.task.2.1]; exact ⟨_, rfl⟩⟩, .inl ⟨rfl, fun r' e q => absurd q (nv (r' := { r with plan := .stop }) rfl r' e)⟩⟩, _, t,
      A.ground, A.slot, List.getElem?_set_self A.room, A.proc,
      A.base.congr (by exact ⟨rfl, rfl, rfl, rfl, rfl⟩) (by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) A.base.approved, ⟨B, D, A.dealt.congr, live _⟩, ?_,
      fun e he => ?_, nodup_noted (fun q => A.apart (by by_contra k; simp [htw.1 (by simpa using k)] at q)) fun e he q => ?_, ?_⟩
    · simp only [en', if_true]
      refine sd rfl fun fit => congrArg (fun σ => some (7 :: σ)) ?_
      rw [ex, A.who.2.2.1]
      conv_rhs => rw [show (ora κ gt gp v c sl wl sign).digest 6 text = digestBytes (digestOf ((seen κ gt gp).digest 6 text)) from (digestBytes_digestOf l64).symm]
      exact (sign_eq own fit _ .certificate _).symm
    · rcases List.mem_cons.1 he with rfl | he
      exacts [⟨rfl, .inr (.inr ⟨.inl rfl, lk, rfl⟩)⟩, ⟨(A.past e he).1, (A.past e he).2.imp (fun q => q) .inl⟩]
    · rcases (A.past e he).2 with k | k <;> rw [q] at k <;> cases k
    · obtain ⟨l, q₁, q₂⟩ := A.log
      exact ⟨_ :: l, congrArg _ q₁, by rw [List.map_cons, drop_enc, digestBytes_digestOf l64]; exact q₂.cons _⟩
theorem enters (F : Facts) : Enters := by
  intro p κ K gt gp z H E Ends sign v c sl l₀ n x wl w y t id B D r u k req b i disk₀ ok sizes ground slot room proc base dealt own on noted shaded hq holds said
    view vote at' st dk
  obtain ⟨s₁, s₂, u', hu, a₁, -, a₃, a₄, a₅, a₆, -, a₈, a₉, -⟩ := shaded.phase
  cases hu
  have A : Ready gt gp z sign w n t B v c sl x wl D r y u l₀ := ⟨⟨ok, sizes, ground, slot, base, dealt, holds⟩, room, proc, said, view,
    fun e he => ⟨(noted.past e he).1, (noted.past e he).2.imp (fun q => q) fun q => q.resolve_right fun q => by cases q.2.2⟩, noted.apart, noted.log,
    shaded.who, shaded.same, ⟨s₁, s₂⟩, a₁, a₃, a₄, a₅, a₆, a₈, a₉⟩
  rcases at' with ⟨halted, rfl, lk, pl⟩ | ⟨rest, V, P, keys, tame, hm⟩
  swap
  · rw [P.seen] at dk
    exact enter_go F on k (W := []) (rest := rest) A own hq vote (by rwa [List.append_nil]) keys tame (by rwa [List.append_nil]) (by simp) le_rfl (by simp) st dk
  obtain rfl : w.s.disk = disk₀ := by rw [dk]; cases t.seen <;> exact List.append_nil _
  obtain rfl : y.n = n := A.who.1
  obtain ⟨u', g, e⟩ : ∃ u' : Pub p, Gives gt gp z H E sign (refresh κ K y u) w (u', true) w ∧ u' = { u with halted := true, events := u'.events, view := u'.view } :=
    ⟨_, halted ▸ Gives.refresh rfl proc, by cases t.seen <;> simp [halted]⟩
  refine ⟨_, w.ends y.n { y with phase := .running { u' with locked := false } } t w.s.first, ?_, fun _ => rfl, by simp [Member.enter, lk],
    effect_ends (fun _ q => q) (fun r' q => by cases q; simp [vote]) (.inl rfl), _, _,
    A.ends (r' := { r with plan := .stop }) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      ⟨⟨holds.members, holds.got⟩, said, fun q => absurd vote q, view, .inl ⟨halted, lk, .inl rfl, pl⟩⟩ ?_⟩
  · unfold enterT
    refine g.bind ?_
    have : skeleton H E y u' = (.stop, false) := by rw [e]; rfl
    simp only [this, if_true, Member.enter, lk, World.ends, Records.Typed.set_same proc]
    exact gives_done rfl _ _
  · rw [e]; exact ⟨a₁, lk.symm, a₃, a₄, a₅, a₆, halted.symm, a₈, a₉, fun q => by rw [halted] at q; cases q⟩
end Gyre.Party.Many

import Refine.SeedEngineFirm.Proof.HonestSearch.BridgeRipe
import Refine.SeedEngineFirm.Proof.Honest.Pair.Message
import Refine.SeedEngineFirm.Proof.Plans.Counts
import Refine.SeedEngineFirm.Statement.Account
/-! # The machine of a firm party on plans with no link -/
noncomputable section
namespace Refine.RobustRuns
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm Refine.SeedEngineFirm.Proof.Safe
open Refine.SeedEngineFirm.Proof.Bridge
open seed_engine.program hiding Ring Unit
open Common (Bytes)
variable {P : Plan} {x : Member} {aes : Cipher} {k : keys.Keys} {α β : Type}

/-! ## No stream runs dry -/
def Wet (a : Halts α) : Prop := a ≠ .error .dry
theorem Wet.pure (a : α) : Wet (pure a) := nofun
theorem Wet.bind {a : Halts α} {f : α → Halts β} (h : Wet a) (hf : ∀ r, a = .ok r → Wet (f r)) : Wet (a >>= f) := by
  cases a with
  | ok r => exact hf r rfl
  | error e => exact fun c => h (by cases c; rfl)
theorem Wet.need (p : Prop) : Wet (need p) := by unfold Batch.need; split <;> nofun
theorem Wet.draws {o : Option α} (h : o.isSome) : Wet (draws o) := by cases o; exacts [(nomatch h), nofun]
theorem Wet.map {a : Halts α} {f : α → β} (h : Wet a) : Wet (f <$> a) := by rw [map_eq_pure_bind]; exact h.bind fun _ _ => .pure _
theorem Wet.ite {c : Prop} [Decidable c] {a b : Halts α} (h : Wet a) (h' : Wet b) : Wet (if c then a else b) := by split <;> assumption
theorem Wet.fold {f : α → β → Halts α} (h : ∀ a b, Wet (f a b)) : ∀ (l : List β) a, Wet (l.foldlM f a)
  | [], _ => .pure _
  | b :: l, a => by rw [List.foldlM_cons]; exact (h a b).bind fun c _ => fold h l c
theorem halts {a : Halts α} (h : Wet a) (h' : a ≠ .error .missing) : ∃ r, a = .ok r := by
  rcases a with (_ | _) | r
  exacts [absurd rfl h, absurd rfl h', ⟨r, rfl⟩]
section
variable (C : Coined)
include C
theorem first_some (t m g c) : (Spread.first P t m (coinsOf g c t.ring)).isSome := by
  unfold Spread.first
  split <;> simp only [Slots.first, Slots.weights, Option.isSome_map]
  exacts [rfl, (C ..).1, rfl, (C ..).2.1]
theorem fold_some (σ : Spread) (t m l g c) : (σ.fold P t m l (coinsOf g c t.ring)).isSome := by
  rcases σ with _ | _ | _ | ⟨_, _⟩ <;> simp only [Spread.fold, Slots.fold, Option.isSome_map]
  exacts [rfl, (C ..).1, (C ..).2.1, rfl]
theorem take_wet (l : x.link = none) (b : Bytes) : Wet (x.take aes k b) := by
  refine .ite (.map (.ite (.ite (.pure _) (.ite ((Wet.need _).bind fun _ _ => .pure _) (.pure _))) ?_)) (.pure _)
  refine .ite (.pure _) (.ite (.pure _) (.ite (.pure _) (Wet.bind ?_ fun _ _ => .ite (.pure _) (Wet.bind (.fold (fun a u => ?_) _ _) fun _ _ => .pure _))))
  · unfold Party.weigh; dsimp only; rw [l]; exact .pure _
  · exact .ite ((Wet.need _).bind fun _ _ => .ite ((Wet.need _).bind fun _ _ => (Wet.draws (fold_some C ..)).bind fun _ _ => .pure _) (.pure _)) (.pure _)
theorem send_wet (l : x.link = none) (c : x.coins = none) : Wet (x.send aes k) := by
  refine .ite (.pure _) (.ite (.pure _) (.ite (.pure _) (.ite (.map (.ite (.pure _) ?_)) (.pure _))))
  have rest (a : Member.Move Unit) : Wet (match a.1 with
      | .error e => pure (.error e, a.2)
      | .ok _ => do
        let b ← a.2.vectors (x.words aes k (x.done + 1))
        match b.1 with
        | .error e => pure (.error e, b.2)
        | .ok out => do
          let c ← b.2.tail aes k (x.done + 1) (x.words aes k (x.done + 1))
          match c.1 with
          | .error e => pure (.error e, c.2)
          | .ok rest =>
            let y : Member := { c.2 with stage := .Sent, sent := c.2.sent ++ [out ++ rest] }
            pure (.ok (out ++ rest), if (revealIn x.plan (x.done + 1)).isSome ∧ IsAudit x.plan then y.close else y) : Halts (Member.Move Bytes)) := by
    split
    · exact .pure _
    refine Wet.bind ((Wet.need _).bind fun _ _ => .ite (.pure _) (.pure _)) fun b _ => ?_
    split
    · exact .pure _
    refine Wet.bind (Wet.bind ?_ fun _ _ => .pure _) fun _ _ => by split <;> exact .pure _
    cases commitIn b.2.plan (x.done + 1)
    exacts [.pure _, Wet.bind ((Wet.need _).bind fun _ _ => .pure _) fun _ _ => .pure _]
  refine .ite ((Wet.pure _).bind fun a _ => rest a) (Wet.bind (Wet.bind ?_ fun a _ => .ite (.pure _) ?_) fun a _ => rest a)
  · have e : (if x.form.Prepares then x.form.linkStep else pure (.ok (), x.form)) = .ok (.ok (), x.form) := by
      unfold Party.linkStep
      rw [show x.form.link = none from l]
      split <;> rfl
    have w : x.form.weighRows = pure x.form := by unfold Party.weighRows; rw [show x.form.coins = none from c]
    simp only [Party.prepare, ite_bind, e]
    refine .ite (.pure _) (.ite (.pure _) (Wet.bind nofun fun _ q => ?_))
    cases q
    exact .ite (.pure _) (.ite (.pure _) (Wet.bind (.ite (w ▸ .pure _) (.pure _)) fun _ _ => (Wet.need _).bind fun _ _ => .pure _))
  · refine Wet.bind (.fold (fun _ _ => .fold (fun _ _ => .ite ((Wet.need _).bind fun _ _ =>
      (Wet.draws (first_some C ..)).bind fun _ _ => .pure _) (.pure _)) _ _) _ _) fun z _ => Wet.bind (.fold (fun m u => ?_) _ _) fun _ _ => .pure _
    refine (Wet.need _).bind fun _ _ => ?_
    have last (m : Mem) := Wet.fold (f := fun m (a : program.firm.Last) => if (step z.plan a.place.val).round.val = z.done + 1 ∧
      Sends (step z.plan a.place.val) z.me then (do
        need (u.level = (testAt z.plan u.check u.ring).blocks.val.length)
        pure { m with handed := update m.handed a.place.val (u.claims.left z.plan m a.slot.val) }) else pure m)
      (fun _ _ => .ite ((Wet.need _).bind fun _ _ => .pure _) (.pure _)) (testAt z.plan u.check u.ring).lasts.val m
    exact .ite ((Wet.need _).bind fun _ _ => (Wet.pure _).bind fun _ _ => last _) ((Wet.pure _).bind fun _ _ => last _)
end

/-! ## take -/
theorem tail_cases (x : Member) (r : ℕ) (b : Bytes) : ∃ t p ph, (x.takeTail r b).2 = { x with tally := t, passed := p, phase := ph } ∧
    (ph = x.phase ∨ (revealIn x.plan r).isSome ∧ (ph = .Closed ∨ ph = .Locked ∧ x.plan.run = false)) := by
  obtain ⟨t, p, ph, e, q⟩ := takeTail_keeps x r b
  refine ⟨t, p, ph, e, ?_⟩
  by_cases c : (revealIn x.plan r).isSome
  · exact q.imp_right fun q => ⟨c, q.imp (·.1) fun q => ⟨q.1, q.2.1⟩⟩
  · have : (x.takeTail r b).2.phase = x.phase := by
      have a : (if (commitIn x.plan r).isSome then x.takeRoot b else (.ok (), x)).2.phase = x.phase := by
        split
        · obtain ⟨t, e⟩ := takeRoot_keeps x b; rw [e]
        · rfl
      unfold Member.takeTail
      rw [Option.not_isSome_iff_eq_none.1 c]
      dsimp only [Option.elim]
      rw [ite_self]; exact a
    exact .inl (by rwa [e] at this)
/-- What a reply leaves: a refusal with no new phase, a step of Join, or a round. -/
def Took (x : Member) (a : Member.Move Unit) : Prop := a.2.plan = x.plan ∧ (∀ c ∈ a.2.crew, c ∈ x.crew) ∧ a.2.asked = x.asked ∧
  ((∃ e, a.1 = .error e ∧ (a.2 = x ∨ a.2.now = .Stopped)) ∨
    x.now = .Joining ∧ (a.2.now = .Joining ∨ a.2.now = .Apart ∨ a.2.now = .Working ∧ a.2.stage = .Ready) ∨
    x.now = .Working ∧ a.2.stage = .Ready ∧ 1 ≤ a.2.done ∧ Mems a.2.plan a.2.me a.2.mem a.2.done a.2.done a.2.done ∧
      (a.2.now = .Working ∨ (revealIn x.plan a.2.done).isSome ∧ (a.2.now = .Closed ∨ a.2.now = .Locked ∧ x.plan.run = false)))
theorem took (G : Good x) {reply a} (e : x.take aes k reply = .ok a) : Took x a := by
  unfold Member.take at e
  split at e
  swap
  · cases halts_pure.1 e; exact ⟨rfl, fun _ => id, rfl, .inl ⟨_, rfl, .inl rfl⟩⟩
  rename_i c
  obtain ⟨z, q, rfl⟩ := halts_map.1 e
  suffices z.2.plan = x.plan ∧ z.2.crew = x.crew ∧ z.2.asked = x.asked ∧ (z.1 = .ok () ∨ z.2.phase ≠ x.phase → Took x z) by
    obtain ⟨_ | _, y⟩ := z
    · split
      exacts [⟨this.1, nofun, this.2.2.1, .inl ⟨_, rfl, .inr (if_pos rfl)⟩⟩, this.2.2.2 (.inr ‹_›)]
    · rw [show Member.ends (.ok _, y) = (.ok (), y) from rfl, ite_self]; exact this.2.2.2 (.inl rfl)
  split at q
  · rename_i n
    obtain ⟨ns, ph⟩ := now_eq n nofun
    unfold Member.joining at q
    split at q
    · obtain ⟨t, e'⟩ := takeRoot_keeps x reply
      cases halts_pure.1 q
      unfold Took
      rw [e']
      exact ⟨rfl, rfl, rfl, fun _ => ⟨rfl, fun _ => id, rfl, .inr (.inl ⟨n, .inl n⟩)⟩⟩
    split at q
    · cases halts_pure.1 (need_bind.1 q).2
      exact ⟨rfl, rfl, rfl, fun _ => ⟨rfl, fun _ => id, rfl, .inr (.inl ⟨n, .inr (.inr ⟨if_neg nofun, rfl⟩)⟩)⟩⟩
    · cases halts_pure.1 q
      exact ⟨rfl, rfl, rfl, fun _ => ⟨rfl, fun _ => id, rfl, .inr (.inl ⟨n, .inr (.inl (if_neg ns))⟩)⟩⟩
  have n := c.2.resolve_left ‹_›
  obtain ⟨ns, ph⟩ := now_eq n nofun
  have h := G.1.1
  unfold Member.taken at q
  dsimp only at q
  split at q
  · cases halts_pure.1 q; exact ⟨rfl, rfl, rfl, by simp⟩
  rename_i s
  obtain ⟨d, M, wa, -⟩ := ((G.2 ns).2.2 ph).2.2 (not_not.1 s)
  split at q
  · cases halts_pure.1 q; exact ⟨rfl, rfl, rfl, by simp⟩
  split at q
  · cases halts_pure.1 q; exact ⟨rfl, rfl, rfl, by simp⟩
  rename_i ok
  have M' := M.read h (after_read h d ok M.shaped fun w => masks_there M wa h)
  obtain ⟨o, -, q⟩ := halts_bind.1 q
  generalize hy : Member.takeTail _ _ _ = y at q
  obtain ⟨t, p, f, ez, u⟩ := hy ▸ tail_cases _ (x.done + 1) _
  have key (z : Member.Move Unit) (l) (e : z.2 = { y.2 with works := l }) :
      z.2.plan = x.plan ∧ z.2.crew = x.crew ∧ z.2.asked = x.asked ∧ (z.1 = .ok () ∨ z.2.phase ≠ x.phase → Took x z) := by
    unfold Took
    rw [e, ez]
    exact ⟨rfl, rfl, rfl, fun _ => ⟨rfl, fun _ => id, rfl, .inr (.inr ⟨n, rfl, Nat.le_add_left .., M',
      u.imp (fun u => (if_neg nofun).trans (u.trans ph)) fun u => ⟨u.1, u.2.imp (fun u => (if_neg nofun).trans u)
        fun u => ⟨(if_neg nofun).trans u.1, u.2⟩⟩⟩)⟩⟩
  split at q
  · cases halts_pure.1 q; exact key _ _ rfl
  · obtain ⟨_, -, q⟩ := halts_bind.1 q
    cases halts_pure.1 q; exact key _ _ rfl

/-! ## send -/
theorem loads_small (h : FirmOk P) {r} (h1 : 1 ≤ r) (h2 : r ≤ rounds P) (i j) : loadAt (loads P r) i j < 2 ^ 48 := by
  have S := Proof.Vectors.spaced h.laid
  have d := Plans.deg_bounds S.terms.1
  have c := Proof.Vectors.counts_lt S h1 h2 (List.filter_sublist (p := fun p => (step P p).packed = none))
  have b := Plans.bundles_le (r := r) S
  rw [cap_eq] at c
  refine (Plans.loadAt_le ..).trans_lt ((Plans.singles_le (f := fun p => 2624 * (step P p).count.val) _
    (fun p hp => Plans.single_le S ((S.rounds r h1 h2).2 p (List.mem_filter.1 hp).1)) _).trans_lt ?_)
  rw [List.sum_map_mul_left]
  have : ((bundles P r).map fun l => l.bytes + l.count).sum ≤ _ := List.sum_le_card_nsmul _ (43 * 2 ^ 32) fun x hx => by
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
    obtain ⟨s, m, q⟩ := Proof.Vectors.packed_is S h1 h2 ((Plans.bundles_sub ..).subset hl) (Plans.bundle_packed hl).1
    have := q.full.2
    have u := Plans.upto_le (c := m) (show 1 ≤ deg P by unfold deg; omega)
    have e : l.count ≤ m := by
      rw [q.count]; rcases q.ring with (e | e | e) | ⟨n, e, -⟩ <;> rw [e] <;> first | exact u | exact le_rfl
    have := Nat.mul_le_mul d.2 e
    rw [q.bytes, cap_eq] at *
    unfold deg at *
    rcases q.ring with (e | e | e) | ⟨n, e, -, a⟩ <;> simp only [e, ringBytes, true_or, if_true, reduceCtorEq, exists_false, or_self, if_false,
      Ring.Z.injEq, exists_eq', or_true]
    case inr => have := Nat.mul_le_mul ‹degreeOf _ * _ ≤ _› a; omega
    all_goals omega
  rw [List.length_map, smul_eq_mul] at this
  omega
/-- What a message leaves. -/
def Sent (x : Member) (a : Member.Move Bytes) : Prop := a.2.plan = x.plan ∧ ∀ out, a.1 = .ok out → out.length < 2 ^ 49 ∧
  a.2.crew = x.crew ∧ a.2.asked = x.asked ∧ a.2.now = x.now ∧ (x.now = .Locked ∨ x.now = .Closed → a.2 = { x with stage := .Verdict })
theorem round_frame {a} (e : x.round aes k = .ok a) {out} (o : a.1 = .ok out) : a.2.crew = x.crew ∧ a.2.asked = x.asked := by
  have pre {y} (g : x.prepare = .ok (.ok (), y)) : y.crew = x.crew ∧ y.asked = x.asked := by
    simp only [Member.prepare] at g
    obtain ⟨_, -, g⟩ := halts_bind.1 g
    split at g
    · rw [← (Prod.mk.inj (halts_pure.1 g)).2]; exact ⟨rfl, rfl⟩
    obtain ⟨u, g2, g⟩ := halts_bind.1 g
    obtain ⟨m, -, g⟩ := halts_bind.1 g
    cases halts_pure.1 g
    have one (a : Member) (c i : ℕ) (b) (e : a.weigh c i = .ok b) (h : a.crew = x.crew ∧ a.asked = x.asked) : b.crew = x.crew ∧ b.asked = x.asked := by
      rw [Proof.weigh_keeps e]; exact h
    have := Honest.Pair.loop_keeps (fun a : Member => a.crew = x.crew ∧ a.asked = x.asked) (fun _ c _ e i =>
      Honest.Pair.loop_keeps (fun a : Member => a.crew = x.crew ∧ a.asked = x.asked) (one · c) _ e i) _ g2 ⟨rfl, rfl⟩
    exact this
  simp only [Member.round] at e
  split at e
  · cases halts_pure.1 e; cases o
  rw [ite_bind] at e
  obtain ⟨⟨_ | _, u⟩, e1, e⟩ := halts_bind.1 e
  · cases halts_pure.1 e; cases o
  have k1 : u.crew = x.crew ∧ u.asked = x.asked := by
    split at e1
    exacts [by cases halts_pure.1 e1; exact ⟨rfl, rfl⟩, pre e1]
  obtain ⟨⟨_ | body, v⟩, e2, e⟩ := halts_bind.1 e
  · cases halts_pure.1 e; cases o
  obtain ⟨_, _, rfl, -⟩ := vectors_ok e2
  obtain ⟨⟨_ | rest, t⟩, e3, e⟩ := halts_bind.1 e
  · cases halts_pure.1 e; cases o
  obtain ⟨_, _, _, rfl, -⟩ := tail_ok e3
  cases halts_pure.1 e
  dsimp only
  split
  · unfold Member.close; split <;> exact k1
  · exact k1
theorem sent (W : Words64) (B : Proof.Below) {X : Ext} (A : Aes X aes) (E : Either k) (G : Good x) {r} (R : Acts r x) (na : ¬ IsAudit x.plan)
    {a} (e : x.send aes k = .ok a) : Sent x a := by
  have cap := cap_eq
  unfold Member.send at e
  split at e
  · cases halts_pure.1 e; exact ⟨rfl, nofun⟩
  have fit : x.On k := not_not.1 ‹_›
  split at e
  · rename_i c
    cases halts_pure.1 e
    refine ⟨rfl, fun _ o => ⟨?_, rfl, rfl, (if_neg nofun).trans ((now_eq c.1 nofun).2.trans c.1.symm), fun _ => rfl⟩⟩
    cases o; rw [Honest.Pair.secret_length]; omega
  split at e
  · rename_i n
    have len := @Proof.reveal_length _ _ R
    obtain ⟨t, q⟩ := reveal_keeps x
    generalize x.reveal = z at e q len
    obtain ⟨_ | out, y⟩ := z <;> dsimp only at q <;> subst q <;> cases halts_pure.1 e
    · exact ⟨rfl, nofun⟩
    · exact ⟨rfl, fun _ o => by cases o; exact ⟨(len rfl).trans (by omega), rfl, rfl, rfl, by simp [n]⟩⟩
  split at e
  swap
  · cases halts_pure.1 e; exact ⟨rfl, nofun⟩
  rename_i n
  obtain ⟨⟨_ | out, z⟩, q, rfl⟩ := halts_map.1 e
  · exact ⟨(round_keeps G n q).1, nofun⟩
  have S := Honest.Pair.round_sent W B A E G R fit n q
  refine ⟨S.same.1, fun _ o => ⟨?_, (round_frame q rfl).1, (round_frame q rfl).2, ?_, by simp [n]⟩⟩
  · cases o
    obtain ⟨t, ⟨T1, T2, T3⟩, -⟩ := S.tail
    have := loads_small G.1.1 (Nat.le_add_left 1 x.done) S.round (loads x.plan (x.done + 1)).length x.me
    suffices (Honest.Pair.tailOf x.plan (x.done + 1) x.me out).length < 2 ^ 33 by
      rw [Honest.Pair.tailOf, List.length_drop] at this; omega
    cases q : revealIn x.plan (x.done + 1) with
    | some c =>
      obtain ⟨p, hp, e1, -⟩ := T2 (by simp [q])
      obtain ⟨⟨s, -, S⟩, -⟩ := R.firm
      have T := S.tally
      rw [show x.tally = some p from hp] at T
      generalize s.pending = o at T
      cases T with
      | some T => rw [e1]; exact T.2.2.2.2.2.trans (by omega)
    | none =>
      cases q' : commitIn x.plan (x.done + 1) with
      | none => rw [T3 q' q]; simp
      | some c => obtain ⟨_, -, e, -⟩ := T1 c q'; rw [e, commitOf, Proof.Desk.digest_length]; omega
  · have := S.phase
    rw [if_neg fun c => na c.2] at this
    exact (if_neg (by simp [Member.ends, this.1])).trans (this.2.trans n.symm)

end Refine.RobustRuns

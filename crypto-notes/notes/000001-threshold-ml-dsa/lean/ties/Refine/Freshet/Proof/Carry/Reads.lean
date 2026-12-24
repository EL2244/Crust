import Refine.Freshet.Statement.Prepare.Reads
import Refine.Freshet.Proof.Round
/-! # What the steps read of G: each function gives the same on the narrowed oracles -/
noncomputable section
namespace Refine.Freshet.Whole
open Common Spec Prepare Classical
open Refine.Nilas (label used first)
namespace Reads
variable {n k : ℕ} {O : Oracles}

theorem g_bytes {l : Bytes} (h : ∀ x, headAt n k l x = none) : (narrow n k O).g l = O.g l := by funext x i; simp [narrow, h]
theorem values_at {l x : Bytes} {p : ℕ} (h : headAt n k l x = some p) (c : l ≠ label "freshet/commit") :
    (narrow n k O).values l x p = O.values l x p := by simp [narrow, h, c]
theorem first_at {l x : Bytes} {p : ℕ} (h : headAt n k l x = some p) : first ((narrow n k O).g l x) p = first (O.g l x) p :=
  congrArg List.ofFn (funext fun i => by simp [narrow, h])
theorem plain {l : Bytes} (h : l ∉ ["freshet/dealer", "freshet/draw", "freshet/commit", "freshet/stream", "freshet/column", "freshet/coins",
    "freshet/spares", "freshet/weights", "freshet/spot", "freshet/multipliers", "freshet/pad"].map label) (x : Bytes) : headAt n k l x = none := by
  simp only [List.map_cons, List.mem_cons, not_or] at h
  rw [headAt, if_neg h.1, if_neg h.2.1, if_neg (by simp only [List.map_cons, List.mem_cons, not_or]; exact h.2.2)]
theorem fromStart {l : Bytes} (h : l ≠ label "freshet/dealer" ∧ l ≠ label "freshet/draw" ∧ l ∈ ["freshet/commit", "freshet/stream", "freshet/column",
    "freshet/coins", "freshet/spares", "freshet/weights", "freshet/spot", "freshet/multipliers", "freshet/pad"].map label) (x : Bytes) :
    headAt n k l x = some 0 := by rw [headAt, if_neg h.1, if_neg h.2.1, if_pos h.2.2]
theorem g_once : (narrow n k O).g (label "freshet/once") = O.g (label "freshet/once") := g_bytes (plain (by decide))
theorem g_ek : (narrow n k O).g (label "freshet/ek") = O.g (label "freshet/ek") := g_bytes (plain (by decide))
theorem g_session : (narrow n k O).g (label "freshet/session") = O.g (label "freshet/session") := g_bytes (plain (by decide))
theorem g_join : (narrow n k O).g (label "freshet/join") = O.g (label "freshet/join") := g_bytes (plain (by decide))
theorem g_cover : (narrow n k O).g (label "freshet/cover") = O.g (label "freshet/cover") := g_bytes (plain (by decide))
theorem g_listed : (narrow n k O).g (label "freshet/listed") = O.g (label "freshet/listed") := g_bytes (plain (by decide))
theorem g_link : (narrow n k O).g (label "freshet/link") = O.g (label "freshet/link") := g_bytes (plain (by decide))
theorem g_sieve : (narrow n k O).g (label "freshet/sieve") = O.g (label "freshet/sieve") := g_bytes (plain (by decide))
theorem g_echo : (narrow n k O).g (label "freshet/echo") = O.g (label "freshet/echo") := g_bytes (plain (by decide))
theorem g_stamp : (narrow n k O).g (label "freshet/stamp") = O.g (label "freshet/stamp") := g_bytes (plain (by decide))
theorem g_leaf : (narrow n k O).g (label "freshet/leaf") = O.g (label "freshet/leaf") := g_bytes (plain (by decide))
theorem g_root : (narrow n k O).g (label "freshet/root") = O.g (label "freshet/root") := g_bytes (plain (by decide))
theorem g_digests : (narrow n k O).g (label "freshet/digests") = O.g (label "freshet/digests") := g_bytes (plain (by decide))
theorem g_back : (narrow n k O).g (label "freshet/back") = O.g (label "freshet/back") := g_bytes (plain (by decide))
theorem g_parcel : (narrow n k O).g (label "freshet/parcel") = O.g (label "freshet/parcel") := g_bytes (plain (by decide))
theorem g_header : (narrow n k O).g (label "freshet/header") = O.g (label "freshet/header") := g_bytes (plain (by decide))
theorem g_deal : (narrow n k O).g (label "freshet/deal") = O.g (label "freshet/deal") := g_bytes (plain (by decide))
theorem g_plan : (narrow n k O).g (label "freshet/plan") = O.g (label "freshet/plan") := g_bytes (plain (by decide))
theorem g_spins : (narrow n k O).g (label "freshet/spins") = O.g (label "freshet/spins") := g_bytes (plain (by decide))
theorem g_grain : (narrow n k O).g (label "freshet/grain") = O.g (label "freshet/grain") := g_bytes (plain (by decide))
theorem g_kem : (narrow n k O).g (label "freshet/kem") = O.g (label "freshet/kem") := g_bytes (plain (by decide))
theorem g_request : (narrow n k O).g (label "freshet/request") = O.g (label "freshet/request") := g_bytes (plain (by decide))
theorem g_table : (narrow n k O).g (label "freshet/table") = O.g (label "freshet/table") := g_bytes (plain (by decide))
theorem g_digest : (narrow n k O).g (label "freshet/digest") = O.g (label "freshet/digest") := g_bytes (plain (by decide))
theorem g_spice : (narrow n k O).g (label "freshet/spice") = O.g (label "freshet/spice") := g_bytes (plain (by decide))
theorem g_tag : (narrow n k O).g (label "freshet/tag") = O.g (label "freshet/tag") := g_bytes (plain (by decide))
theorem g_check : (narrow n k O).g (label "freshet/check") = O.g (label "freshet/check") := g_bytes (plain (by decide))
theorem g_key : (narrow n k O).g (label "freshet/key") = O.g (label "freshet/key") := g_bytes (plain (by decide))
theorem g_salt : (narrow n k O).g (label "freshet/salt") = O.g (label "freshet/salt") := g_bytes (plain (by decide))
theorem v_stream (x) : (narrow n k O).values (label "freshet/stream") x 0 = O.values (label "freshet/stream") x 0 :=
  values_at (fromStart (by decide) x) (by decide)
theorem v_column (x) : (narrow n k O).values (label "freshet/column") x 0 = O.values (label "freshet/column") x 0 :=
  values_at (fromStart (by decide) x) (by decide)
theorem v_coins (x) : (narrow n k O).values (label "freshet/coins") x 0 = O.values (label "freshet/coins") x 0 :=
  values_at (fromStart (by decide) x) (by decide)
theorem v_spares (x) : (narrow n k O).values (label "freshet/spares") x 0 = O.values (label "freshet/spares") x 0 :=
  values_at (fromStart (by decide) x) (by decide)
theorem v_weights (x) : (narrow n k O).values (label "freshet/weights") x 0 = O.values (label "freshet/weights") x 0 :=
  values_at (fromStart (by decide) x) (by decide)
theorem v_spot (x) : (narrow n k O).values (label "freshet/spot") x 0 = O.values (label "freshet/spot") x 0 :=
  values_at (fromStart (by decide) x) (by decide)
theorem v_multipliers (x) : (narrow n k O).values (label "freshet/multipliers") x 0 = O.values (label "freshet/multipliers") x 0 :=
  values_at (fromStart (by decide) x) (by decide)
theorem v_pad (x) : (narrow n k O).values (label "freshet/pad") x 0 = O.values (label "freshet/pad") x 0 :=
  values_at (fromStart (by decide) x) (by decide)
theorem gq_commit : (narrow n k O).gq (label "freshet/commit") = O.gq (label "freshet/commit") := by funext x; simp [narrow]
theorem same_h : (narrow n k O).h = O.h := rfl
theorem same_keygen : (narrow n k O).keygen = O.keygen := rfl
theorem same_sign : (narrow n k O).sign = O.sign := rfl
theorem same_verify : (narrow n k O).verify = O.verify := rfl
theorem same_kemKey : (narrow n k O).kemKey = O.kemKey := rfl
theorem same_encaps : (narrow n k O).encaps = O.encaps := rfl
theorem same_decaps : (narrow n k O).decaps = O.decaps := rfl
theorem onceSeed_n : onceSeed (narrow n k O) = onceSeed O := by
  funext; unfold onceSeed; simp only [bytesG, g_once]
theorem keyDig_n : keyDig (narrow n k O) = keyDig O := by
  funext; unfold keyDig; simp only [bytesG, g_ek]
theorem sessionId_n : sessionId (narrow n k O) = sessionId O := by
  funext; unfold sessionId; simp only [bytesG, g_session]
theorem joinBody_n : joinBody (narrow n k O) = joinBody O := by
  funext; unfold joinBody; simp only [bytesG, g_join]
theorem commit_n : commit (narrow n k O) = commit O := by
  funext; unfold commit; simp only [gq_commit]
theorem cover_n : Prepare.cover (narrow n k O) = Prepare.cover O := by
  funext; unfold Prepare.cover; simp only [g_cover]
theorem listed_n : listed (narrow n k O) = listed O := by
  funext; unfold listed; simp only [bytesG, g_listed]
theorem stream_n : stream (narrow n k O) = stream O := by
  funext; unfold stream; simp only [valsG, v_stream]
theorem link_n : link (narrow n k O) = link O := by
  funext; unfold link; simp only [bytesG, g_link]
theorem sieve_n : sieve (narrow n k O) = sieve O := by
  funext; unfold sieve; simp only [bytesG, g_sieve]
theorem echoTag_n : echoTag (narrow n k O) = echoTag O := by
  funext; unfold echoTag; simp only [bytesG, g_echo]
theorem stamp_n : stamp (narrow n k O) = stamp O := by
  funext; unfold stamp; simp only [bytesG, g_stamp]
theorem columnPad_n : columnPad (narrow n k O) = columnPad O := by
  funext; unfold columnPad; simp only [valsG, v_column]
theorem leaf_n : leaf (narrow n k O) = leaf O := by
  funext; unfold leaf; simp only [bytesG, g_leaf]
theorem root_n : root (narrow n k O) = root O := by
  funext; unfold root; simp only [bytesG, g_root]
theorem digestsDig_n : digestsDig (narrow n k O) = digestsDig O := by
  funext; unfold digestsDig; simp only [bytesG, g_digests]
theorem backDig_n : backDig (narrow n k O) = backDig O := by
  funext; unfold backDig; simp only [bytesG, g_back]
theorem parcelDig_n : parcelDig (narrow n k O) = parcelDig O := by
  funext; unfold parcelDig; simp only [bytesG, g_parcel]
theorem headerDig_n : headerDig (narrow n k O) = headerDig O := by
  funext; unfold headerDig; simp only [bytesG, g_header]
theorem dealDig_n : dealDig (narrow n k O) = dealDig O := by
  funext; unfold dealDig; simp only [bytesG, g_deal]
theorem planDig_n : planDig (narrow n k O) = planDig O := by
  funext; unfold planDig; simp only [bytesG, g_plan]
theorem spin_n : spin (narrow n k O) = spin O := by
  funext; unfold spin; simp only [g_spins]
theorem coins_n : coins (narrow n k O) = coins O := by
  funext; unfold coins; simp only [valsG, v_coins]
theorem sort_n : sort (narrow n k O) = sort O := by
  funext g sh deal i
  have e : valsG (narrow n k O) "freshet/spares" (deal ++ Rust.le 1 i) 0 = valsG O "freshet/spares" (deal ++ Rust.le 1 i) 0 := by
    funext; simp only [valsG, v_spares]
  unfold sort
  rw [e]
theorem sortAll_n : sortAll (narrow n k O) = sortAll O := by
  funext; unfold sortAll; simp only [sort_n]
theorem testWeights_n : testWeights (narrow n k O) = testWeights O := by
  funext; unfold testWeights; simp only [valsG, v_weights]
theorem Dealing_close_n : Dealing.close (narrow n k O) = Dealing.close O := by
  funext; unfold Dealing.close; simp only [testWeights_n]
theorem salted_n : salted (narrow n k O) = salted O := by
  funext; unfold salted; simp only [bytesG, g_grain]
theorem leaves_n : leaves (narrow n k O) = leaves O := by
  funext; unfold leaves; simp only [leaf_n, salted_n]
theorem Sealed_n : Sealed (narrow n k O) = Sealed O := by
  funext; unfold Sealed; simp only [same_verify, keyDig_n, digestsDig_n, headerDig_n]
theorem Named_n : Named (narrow n k O) = Named O := by
  funext; unfold Named; simp only [parcelDig_n]
theorem receive_n : receive (narrow n k O) = receive O := by
  funext; unfold receive; simp only [same_decaps, stream_n, link_n, sieve_n, root_n, testWeights_n, leaves_n]
theorem spotSums_n : spotSums (narrow n k O) = spotSums O := by
  funext; unfold spotSums; simp only [valsG, v_spot]
theorem Members_Signed_n : Members.Signed (narrow n k O) = Members.Signed O := by
  funext; unfold Members.Signed; simp only [same_verify]
theorem readTable_n : readTable (narrow n k O) = readTable O := by
  funext; unfold readTable; simp only [bytesG, g_table]
theorem Links_echo_n : Links.echo (narrow n k O) = Links.echo O := by
  funext; unfold Links.echo; simp only [echoTag_n]
theorem Links_hold_n : Links.hold (narrow n k O) = Links.hold O := by
  funext; unfold Links.hold; simp only [echoTag_n]
theorem oneTime_n : oneTime (narrow n k O) = oneTime O := by
  funext; unfold oneTime; simp only [same_keygen]
theorem hello_n : hello (narrow n k O) = hello O := by
  funext; unfold hello; simp only [onceSeed_n, keyDig_n, oneTime_n]
theorem Greeted_join_n : Greeted.join (narrow n k O) = Greeted.join O := by
  funext; unfold Greeted.join; simp only [bytesG, g_kem, same_kemKey, keyDig_n, sessionId_n, joinBody_n]
theorem Joined_admit_n : Joined.admit (narrow n k O) = Joined.admit O := by
  funext; unfold Joined.admit; simp only [keyDig_n, joinBody_n, Members_Signed_n]
theorem sealAll_n : sealAll (narrow n k O) = sealAll O := by
  funext; unfold sealAll; simp only [same_encaps, keyDig_n]
theorem Drawn_rootFor_n : Drawn.rootFor (narrow n k O) = Drawn.rootFor O := by
  funext; unfold Drawn.rootFor; simp only [sieve_n, root_n, leaves_n]
theorem Drawn_parcel_n : Drawn.parcel (narrow n k O) = Drawn.parcel O := by
  funext; unfold Drawn.parcel; simp only [stream_n]
theorem Drawn_header_n : Drawn.header (narrow n k O) = Drawn.header O := by
  funext; unfold Drawn.header; simp only [digestsDig_n, backDig_n, parcelDig_n, Dealing_close_n, Drawn_rootFor_n, Drawn_parcel_n]
theorem Drawn_seal_n : Drawn.«seal» (narrow n k O) = Drawn.«seal» O := by
  funext; unfold Drawn.«seal»; simp only [same_sign, link_n, sieve_n, headerDig_n, oneTime_n, Drawn_parcel_n, Drawn_header_n]
theorem Dealt_take_n : Dealt.take (narrow n k O) = Dealt.take O := by
  funext; unfold Dealt.take; simp only [headerDig_n, Sealed_n, Named_n, receive_n]
theorem Checked_echo_n : Checked.echo (narrow n k O) = Checked.echo O := by
  funext; unfold Checked.echo; simp only [dealDig_n, Links_echo_n]
theorem DealEchoed_covered_n : DealEchoed.covered (narrow n k O) = DealEchoed.covered O := by
  funext; unfold DealEchoed.covered; simp only [stamp_n, columnPad_n]
theorem DealEchoed_spares_n : DealEchoed.spares (narrow n k O) = DealEchoed.spares O := by
  funext; unfold DealEchoed.spares; simp only [sortAll_n, spotSums_n, Links_hold_n, DealEchoed_covered_n]
theorem Spared_show_n : Spared.show (narrow n k O) = Spared.show O := by
  funext; unfold Spared.show; simp only [salted_n, leaves_n]
theorem Plan_keys_n : Plan.keys (narrow n k O) = Plan.keys O := by
  funext; unfold Plan.keys; simp only [commit_n]
theorem Spared_echo_n : Spared.echo (narrow n k O) = Spared.echo O := by
  funext; unfold Spared.echo; simp only [planDig_n, Links_echo_n]
theorem PlanEchoed_nonce_n : PlanEchoed.nonce (narrow n k O) = PlanEchoed.nonce O := by
  funext; unfold PlanEchoed.nonce; simp only [spin_n]
theorem PlanEchoed_open_n : PlanEchoed.open (narrow n k O) = PlanEchoed.open O := by
  funext; unfold PlanEchoed.open; simp only [Links_hold_n, PlanEchoed_nonce_n]
theorem tableFrom_n : tableFrom (narrow n k O) = tableFrom O := by
  funext; unfold tableFrom; simp only [readTable_n]
theorem Opened_uncover_n : Prepare.Opened.uncover (narrow n k O) = Prepare.Opened.uncover O := by
  funext; unfold Prepare.Opened.uncover; simp only [stamp_n, columnPad_n]
theorem Opened_decodeRows_n : Prepare.Opened.decodeRows (narrow n k O) = Prepare.Opened.decodeRows O := by
  funext; unfold Prepare.Opened.decodeRows; simp only [coins_n, Opened_uncover_n]
variable [Lock]
theorem Opened_vouch_n : Prepare.Opened.vouch (narrow n k O) = Prepare.Opened.vouch O := by
  funext; unfold Prepare.Opened.vouch; simp only [onceSeed_n, Plan_keys_n, tableFrom_n, Opened_decodeRows_n]
theorem digest_n : Spec.digest (narrow n k O) = Spec.digest O := by
  funext; unfold Spec.digest; simp only [bytesG, g_digest]
theorem multiplier_n : multiplier (narrow n k O) = multiplier O := by
  funext; unfold multiplier; simp only [valsG, v_multipliers]
theorem spice_n : spice (narrow n k O) = spice O := by
  funext; unfold spice; simp only [bytesG, g_spice]
theorem tag_n : Spec.tag (narrow n k O) = Spec.tag O := by
  funext; unfold Spec.tag; simp only [bytesG, g_tag]
theorem check_n : check (narrow n k O) = check O := by
  funext; unfold check; simp only [bytesG, g_check, g_key]
theorem salt_n : salt (narrow n k O) = salt O := by
  funext; unfold salt; simp only [bytesG, g_salt]
theorem pad_n : pad (narrow n k O) = pad O := by
  funext; unfold pad; simp only [valsG, v_pad]
theorem readClaim_n : readClaim (narrow n k O) = readClaim O := by
  funext; unfold readClaim; simp only [digest_n, salt_n]
theorem Claim_body_n : Claim.body (narrow n k O) = Claim.body O := by
  funext; unfold Claim.body; simp only [check_n]
theorem checkClaim_n : checkClaim (narrow n k O) = checkClaim O := by
  funext; unfold checkClaim; simp only [Members_Signed_n, readClaim_n, Claim_body_n]
theorem Opened_challenge_n : Spec.Opened.challenge (narrow n k O) = Spec.Opened.challenge O := by
  funext; unfold Spec.Opened.challenge; simp only [same_h]
theorem mix_n : mix (narrow n k O) = mix O := by
  funext; unfold mix; simp only [multiplier_n]
theorem Holding_ballot_n : Holding.ballot (narrow n k O) = Holding.ballot O := by
  funext; unfold Holding.ballot; simp only [spice_n, tag_n, check_n]
theorem Holding_notarize_n : Holding.notarize (narrow n k O) = Holding.notarize O := by
  funext; unfold Holding.notarize; simp only [digest_n, mix_n, Holding_ballot_n]
theorem Holding_finalize_n : Holding.finalize (narrow n k O) = Holding.finalize O := by
  funext; unfold Holding.finalize; simp only [pad_n, Opened_challenge_n, Holding_ballot_n]
omit [Lock] in
theorem draw_n {sid : Bytes} (hs : sid.length = 64) (i : ℕ) {a : ℕ} (ha : a < 2 ^ 16) (seed : Bytes) {w₁ w₂ : Fin 6 → ℤ}
    (h : 4096 * used w₁ * 5 + 4096 * used w₂ * 6 + 48 = if a < k then 90160 else 200752) :
    draw (narrow n k O) sid i a seed w₁ w₂ = draw O sid i a seed w₁ w₂ := by
  have e : headAt n k (label "freshet/draw") (sid ++ lotName i a ++ seed) = some (4096 * used w₁ * 5 + 4096 * used w₂ * 6 + 48) := by
    rw [headAt, if_neg (by decide), if_pos rfl, h, lotName, ← List.append_assoc, List.append_assoc _ (be 2 a),
      numberAt_be _ _ (by simp [hs, Rust.le]) (by omega)]
  simp only [draw, bytesG, valsG, first_at e, values_at e (by decide)]
omit [Lock] in
theorem form_n (g : Group) (sh : Shape) {sid : Bytes} (hs : sid.length = 64) (i : ℕ) {a : ℕ} (ha : a < 2 ^ 16) (seed : Bytes) :
    Prepare.form (narrow n sh.keyLots O) g sh sid i a seed = Prepare.form O g sh sid i a seed := by
  unfold Prepare.form
  split
  · rename_i c
    rw [draw_n hs i ha seed (by rw [if_pos c]; decide), commit_n]
  · rename_i c
    rw [draw_n hs i ha seed (by rw [if_neg c]; unfold Spec.Setting.last; split_ifs <;> decide), cover_n]
omit [Lock] in
theorem new_n (g : Group) (sh : Shape) {sid : Bytes} (hs : sid.length = 64) (hl : sh.lots g ≤ 2 ^ 16) (i : ℕ) (fresh) :
    Prepare.Dealing.new (narrow n sh.keyLots O) g sh sid i fresh = Prepare.Dealing.new O g sh sid i fresh := by
  have kl : sh.keyLots ≤ sh.lots g := by unfold Shape.lots; omega
  have c {α : Type} {l : List ℕ} (hl' : ∀ a ∈ l, a < 2 ^ 16) (f : ℕ → Prepare.Lot → List α) :
      (l.flatMap fun a => f a (Prepare.form (narrow n sh.keyLots O) g sh sid i a (RangeKeys.Spec.seedBytes (RangeKeys.Spec.cut fresh (17 * a) 17)))) =
        l.flatMap fun a => f a (Prepare.form O g sh sid i a (RangeKeys.Spec.seedBytes (RangeKeys.Spec.cut fresh (17 * a) 17))) :=
    List.flatMap_congr fun a h => by rw [form_n g sh hs i (hl' a h)]
  have r1 : ∀ a ∈ List.range sh.keyLots, a < 2 ^ 16 := fun a h => by have := List.mem_range.1 h; omega
  have r2 : ∀ a ∈ List.range (sh.lots g), a < 2 ^ 16 := fun a h => by have := List.mem_range.1 h; omega
  have r3 : ∀ a ∈ List.range' sh.keyLots (sh.lots g - sh.keyLots), a < 2 ^ 16 := fun a h => by have := List.mem_range'_1.1 h; omega
  unfold Prepare.Dealing.new
  simp only [listed_n, c r1 fun _ t => t.vals, c r1 fun _ t => t.digest, c r2 fun _ t => t.body, fun u => c r2 fun _ t => t.atSlot g.s u,
    fun m => c r3 fun a t => listed O sid i a m t.op]
omit [Lock] in
theorem deal_n (g : Group) (x : Joined) (hs : x.session.sid.length = 64) (hl : x.session.shape.lots g ≤ 2 ^ 16) (req seed lasting : Bytes) :
    x.deal (narrow g.s.n x.session.shape.keyLots O) g req seed lasting = x.deal O g req seed lasting := by
  have e (y : Bytes) : headAt g.s.n x.session.shape.keyLots (label "freshet/dealer") y = some (32 * (g.s.n + 1)) := if_pos rfl
  unfold Joined.deal Joined.draw
  simp only [bytesG, valsG, g_request, first_at (e _), values_at (e _) (by decide), Joined_admit_n, sealAll_n, new_n g _ hs hl, stream_n, Drawn_seal_n]
end Reads

theorem readsApart : ReadsApart := by
  intro _ O g sh me seed lasting x c h
  open Reads in
  cases x <;> cases c <;> simp only [step, hello_n, Greeted_join_n, Dealt_take_n, Checked_echo_n, DealEchoed_spares_n, Spared_show_n, Spared_echo_n,
    PlanEchoed_open_n, Opened_vouch_n, Holding_notarize_n, checkClaim_n, Holding_finalize_n]
  obtain ⟨a, b, c⟩ := h _ rfl
  rw [← b, deal_n g _ a c]

end Refine.Freshet.Whole

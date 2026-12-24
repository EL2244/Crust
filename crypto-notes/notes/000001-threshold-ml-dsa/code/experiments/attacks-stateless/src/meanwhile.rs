//! The box for a request that comes while a party is at work on another one. As built a call is one step, so nothing
//! reads the box. A variant adds a place inside a step at which the party takes the request.

/// Leaves a request in the box.
pub fn post(request: &[u8]) {
    let _ = request;
}

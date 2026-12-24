//! An OPRF server over plain HTTP: GET /key, POST /evaluate. It makes a V192 key at each start and prints its
//! reference. Put it behind a proxy that does TLS, buffers whole requests (a slow client holds this server) and
//! counts them: each answer gives the client an output.

use std::io::{BufRead, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
use sylvanite::{Server, Suite, V192, Wiping};

#[global_allocator]
static ALLOCATOR: Wiping<std::alloc::System> = Wiping(std::alloc::System);

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

fn answer(server: &Server<V192>, public: &[u8], stream: &TcpStream) -> Result<Vec<u8>> {
    stream.set_read_timeout(Some(std::time::Duration::from_secs(10)))?;
    let mut r = BufReader::new(stream);
    let head: Vec<String> = (&mut r).take(4096).lines().map_while(|l| l.ok().filter(|l| !l.is_empty())).collect();
    if head.first().is_some_and(|l| l.starts_with("GET /key ")) {
        return Ok(public.to_vec());
    }
    let length = head.iter().find_map(|l| l.to_ascii_lowercase().strip_prefix("content-length:")?.trim().parse().ok());
    let mut request = vec![0; length.filter(|&n| n <= V192::MAX_REQUEST_LEN).ok_or("length")?];
    r.read_exact(&mut request)?;
    head.first().filter(|l| l.starts_with("POST /evaluate ")).ok_or("path")?;
    Ok(server.blind_evaluate(&request, b"")?)
}

fn main() -> Result<()> {
    let listener = TcpListener::bind(std::env::args().nth(1).ok_or("ADDRESS")?)?;
    let (server, public) = Server::<V192>::generate(&mut sylvanite::SysRng)?;
    let reference: String = server.key_ref().as_bytes().iter().map(|b| format!("{b:02x}")).collect();
    println!("http://{} {reference}", listener.local_addr()?);
    for mut stream in listener.incoming().flatten() {
        let (status, body) = answer(&server, &public, &stream).map_or((400, Vec::new()), |b| (200, b));
        let head = format!("HTTP/1.1 {status} \r\nContent-Length: {}\r\nAccess-Control-Allow-Origin: *\r\nConnection: close\r\n\r\n", body.len());
        let _ = stream.write_all(&[head.as_bytes(), &body].concat());
        if server.faulted() {
            return Err("fault: replace the machine".into());
        }
    }
    Ok(())
}
